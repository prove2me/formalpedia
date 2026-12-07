-- Prove2me | Theorems.hex_5c.hex_9e.Thm_GlobalTheory_JSW_NzSph_act_fin_mul
-- name    : GlobalTheory.JSW.NzSph.act_fin_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:40:29.025502+00:00
-- url     : https://prove2.me/theorems/5c9e457a-5c94-5a03-827c-8507c94d7dad
-- title:
--   Nz Sph: act fin mul
-- statement:
--   The Nz Sph construction uses the act fin mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSphericalCuspFormWhittakerNeZero.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSphericalCuspFormWhittakerNeZero.lean#L72-L75

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_97.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSphericalVectorOfSatakeFamilyStatement
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishingStatement
import Definitions.hex_db.hex_c2.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Spherical
import Definitions.hex_18.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicGLMemIntegralCofinitePlacesStatement
import Definitions.hex_a5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicGLAgreeOutsideTrivialOnFinsetStatement
import Definitions.hex_73.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionAdicCompletionGLDiagonalPoweStatement
import Definitions.hex_09.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAutomorphicFormFixedOfLocallyIntegralFixedStatement
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericalCuspFormWhittakerNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.NzSph
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.MultiplicityOne
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.JSW.NzSph.act_fin_mul (k k' : GL (Fin a) (Af E)) (φ : Sm E a) :
    act (.fin (k * k')) φ = act (.fin k) (act (.fin k') φ) := by sorry
