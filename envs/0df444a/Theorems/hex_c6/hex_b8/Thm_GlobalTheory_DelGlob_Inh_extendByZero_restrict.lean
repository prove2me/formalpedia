-- Prove2me | Theorems.hex_c6.hex_b8.Thm_GlobalTheory_DelGlob_Inh_extendByZero_restrict
-- name    : GlobalTheory.DelGlob.Inh.extendByZero_restrict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:43.312486+00:00
-- url     : https://prove2.me/theorems/c6b879ea-5c50-516d-8181-39a662408331
-- title:
--   Inh: extend By Zero restrict
-- statement:
--   The Inh construction uses the extend By Zero restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsRealisesNeOne.lean#L305-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsRealisesNeOne.lean#L305-L307

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
variable {Ω : Type} [Field Ω]
attribute [instance] GTerm.fld GTerm.nf GTerm.alg GTerm.cl GTerm.algK GTerm.tow
open GlobalTheory.DelGlob.Inh
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
variable (k : Type) [Field k] [Algebra k Ω] [Algebra k L] [IsScalarTower k L Ω]
omit [NumberField L] [IsAlgClosure L Ω]

theorem GlobalTheory.DelGlob.Inh.extendByZero_restrict (χ : G L Ω →* ℂˣ) (τ : G L Ω) : ext0 k χ (resG k L Ω τ) = χ τ := by sorry
