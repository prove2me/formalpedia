-- Prove2me | Theorems.hex_6d.hex_f0.Thm_GlobalTheory_Amp_RConj_conj_p
-- name    : GlobalTheory.Amp.RConj.conj_p
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:18:28.638061+00:00
-- url     : https://prove2.me/theorems/6df0afe9-40a2-54dd-8a62-97f45fdf63c4
-- title:
--   RConj: conj p
-- statement:
--   The RConj construction uses the conj p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L422-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L422-L512

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}

theorem GlobalTheory.Amp.RConj.conj_p {j : ℕ} {g : Mat k r} {c : ℂ} {Y Z : Matrix (Fin r) (Fin r) ℂ} {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hg : HasBlocks g (c • Fj r j) Y Z M) (hc : ‖c‖ = 1) (hM : M ∈ UH (Hb k))
    (hZ : ∀ a b : Fin r, j ≤ a.val ∨ j ≤ b.val → Z a b = 0)
    (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (hB : ∀ a : Fin r, a.val < j → B a = 0)
    (hS : ∀ a b : Fin r, a.val < j ∨ b.val < j → S a b = 0) :
    g * pEl k r B S = pEl k r (fun a => star c • M *ᵥ B a) S * g := by sorry
