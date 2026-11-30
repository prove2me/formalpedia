-- Prove2me | Theorems.hex_5d.hex_18.Thm_GlobalTheory_SUChartSection_hermC_mulVec
-- name    : GlobalTheory.SUChartSection.hermC_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:04:54.085728+00:00
-- url     : https://prove2.me/theorems/5d18bb3a-59ed-461b-a64f-93b93a984662
-- title:
--   SUChart Section: herm C mul Vec
-- statement:
--   The SUChart Section construction uses the herm C mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHermitianFormUnitaryChartSection.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHermitianFormUnitaryChartSection.lean#L16-L23

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_fd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SUChartSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUChartSection.hermC_mulVec (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (M : Matrix (Fin r) (Fin r) ℂ)
    (u v : Fin r → ℂ) :
    hermC τ G (M *ᵥ u) (M *ᵥ v) = u ⬝ᵥ (gram τ G M *ᵥ fun l => conj (v l)) := by sorry
