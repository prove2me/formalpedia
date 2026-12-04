-- Prove2me | Theorems.hex_b4.hex_ee.Thm_GlobalTheory_JSW_SphVec_exists_sphVec_of_isSpherical
-- name    : GlobalTheory.JSW.SphVec.exists_sphVec_of_isSpherical
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:14.207516+00:00
-- url     : https://prove2.me/theorems/b4ee5843-f676-5e5f-950d-2e23b73b60ed
-- title:
--   Sph Vec: exists sph Vec of is Spherical
-- statement:
--   The Sph Vec construction uses the exists sph Vec of is Spherical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSphericalVectorOfSatakeFamily.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSphericalVectorOfSatakeFamily.lean#L105-L119

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalTranslationCompCommutingOperator
import Definitions.hex_69.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSphericalVectorOfSatakeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SphVec
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.LFun
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.SphVec.exists_sphVec_of_isSpherical (π : CuspSub E a) (S : Set (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ w ∉ S, GlobalTheory.LGrp.IsSpherical (π.locRep w) (KGL w a)) :
    ∃ φ ∈ π.V, φ ≠ 0 ∧ ∀ w ∉ S, ∀ k ∈ KGL w a, act (.fin (locGL E a w k)) φ = φ := by sorry
