-- Prove2me | Theorems.hex_97.hex_63.Thm_GlobalTheory_GaugeEx_GramPair_hform_mulVec
-- name    : GlobalTheory.GaugeEx.GramPair.hform_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:11.428223+00:00
-- url     : https://prove2.me/theorems/9763233e-d3ae-57d5-adf6-7b12db407fab
-- title:
--   Gram Pair: hform mul Vec
-- statement:
--   The Gram Pair construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean#L17-L24

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramPair
variable {A : Type} [CommRing A] (s : A →+* A) {M N : ℕ} (G : Matrix (Fin M) (Fin M) A)

theorem GlobalTheory.GaugeEx.GramPair.hform_mulVec (P : Matrix (Fin M) (Fin N) A) (x y : Fin N → A) :
    Formalism.UG.hform s G (P *ᵥ x) (P *ᵥ y) = Formalism.UG.hform s (Formalism.UG.cT s P * G * P) x y := by sorry
