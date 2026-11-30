-- Prove2me | Theorems.hex_af.hex_6d.Thm_GlobalTheory_SUCovolConj_hermC_map_of_herm
-- name    : GlobalTheory.SUCovolConj.hermC_map_of_herm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:23:59.45381+00:00
-- url     : https://prove2.me/theorems/af6d637b-4940-5db0-a10f-99caa5b29f1c
-- title:
--   SUCovol Conj: herm C map of herm
-- statement:
--   The SUCovol Conj construction uses the herm C map of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianGramDiagonalSignatureUnitary.lean#L76-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianGramDiagonalSignatureUnitary.lean#L76-L101

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianGramDiagonalSignatureUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCovolConj
open MeasureTheory Set
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUCovolConj.hermC_map_of_herm (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (γ : Matrix (Fin r) (Fin r) E)
    (h2 : ∀ x y, herm G (γ *ᵥ x) (γ *ᵥ y) = herm G x y) (u w : Fin r → ℂ) :
    hermC τ G (γ.map τ *ᵥ u) (γ.map τ *ᵥ w) = hermC τ G u w := by sorry
