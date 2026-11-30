-- Prove2me | Theorems.hex_4a.hex_07.Thm_GlobalTheory_Doubling_HgtDenom_det_adjugate_mem
-- name    : GlobalTheory.Doubling.HgtDenom.det_adjugate_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:10:04.639292+00:00
-- url     : https://prove2.me/theorems/4a0702b6-5ff2-54ec-8749-7388ba69ecfa
-- title:
--   Hgt Denom: det adjugate mem
-- statement:
--   The Hgt Denom construction uses the det adjugate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionLocal.lean#L10-L16

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_2a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.Doubling GlobalTheory.Doubling.HgtDenom

theorem GlobalTheory.Doubling.HgtDenom.det_adjugate_mem {A : Type} [CommRing A] (S : Subring A) {n : ℕ} (M : Matrix (Fin n) (Fin n) A)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S ∧ ∀ i j, M.adjugate i j ∈ S := by sorry
