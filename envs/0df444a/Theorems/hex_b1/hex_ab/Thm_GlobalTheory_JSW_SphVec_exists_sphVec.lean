-- Prove2me | Theorems.hex_b1.hex_ab.Thm_GlobalTheory_JSW_SphVec_exists_sphVec
-- name    : GlobalTheory.JSW.SphVec.exists_sphVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:11.933324+00:00
-- url     : https://prove2.me/theorems/b1abab18-b3ca-5b81-a415-c9fa91c03aae
-- title:
--   Sph Vec: exists sph Vec
-- statement:
--   The Sph Vec construction uses the exists sph Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSphericalVectorOfSatakeFamily.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalSphericalVectorOfSatakeFamily.lean#L121-L124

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

theorem GlobalTheory.JSW.SphVec.exists_sphVec (π : CuspSub E a) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : ∀ w ∉ S, ∃ B, HasSatGL w (π.locRep w) B) :
    ∃ φ ∈ π.V, φ ≠ 0 ∧ ∀ w ∉ S, ∀ k ∈ KGL w a, act (.fin (locGL E a w k)) φ = φ := by sorry
