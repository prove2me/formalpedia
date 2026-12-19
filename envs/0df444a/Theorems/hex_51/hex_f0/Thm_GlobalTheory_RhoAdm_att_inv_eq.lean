-- Prove2me | Theorems.hex_51.hex_f0.Thm_GlobalTheory_RhoAdm_att_inv_eq
-- name    : GlobalTheory.RhoAdm.att_inv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:28:49.668813+00:00
-- url     : https://prove2.me/theorems/51f0f330-73e9-593c-a2b2-79665054b23c
-- title:
--   Rho Adm: att inv eq
-- statement:
--   The Rho Adm construction uses the att inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UntwistedRepresentationOrdinaryTriangularShape.lean#L171-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UntwistedRepresentationOrdinaryTriangularShape.lean#L171-L183

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixingMulFrobAt
import Definitions.hex_3f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoTwCont
import Definitions.hex_ac.hex_6b.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ValuationIntCastLtOneIff
import Definitions.hex_90.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UntwistedRepresentationOrdinaryTriangularShape
import Theorems.hex_5c.hex_51.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_adjugate
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.CyclotomicQExpansion
open Polynomial
open scoped Matrix MatrixGroups Pointwise
open GlobalTheory GlobalTheory.RhoAdm
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.RhoAdm.att_inv_eq (e : ℕ) (W : R2 Ω l) (χ : G ℚ Ω →* (Qbar l)ˣ) (s : G ℚ Ω) :
    (tw W (cycBar ℚ Ω l ^ (-(e : ℤ)) * (dt W)⁻¹ * χ) s⁻¹ : Matrix (Fin 2) (Fin 2) (Qbar l)) =
      (unTw W e χ s : Matrix (Fin 2) (Fin 2) (Qbar l)).adjugate := by sorry
