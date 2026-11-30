-- Prove2me | Theorems.hex_cb.hex_1b.Thm_GlobalTheory_T_complexHermitianForm_unitaryChartSection
-- name    : GlobalTheory.T.complexHermitianForm_unitaryChartSection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:26:10.241883+00:00
-- url     : https://prove2.me/theorems/cb1b0721-e8ff-4164-b804-56dab01a89bd
-- title:
--   T: complex Hermitian Form unitary Chart Section
-- statement:
--   The T construction uses the complex Hermitian Form unitary Chart Section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHermitianFormUnitaryChartSectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHermitianFormUnitaryChartSectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSection
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_05.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSectionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.complexHermitianForm_unitaryChartSection : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ {w : V (nd X)}, cpt X x w ∈ X.dom → ∀ (τ : X.Ψ) (u v : Fin r → ℂ), hermC τ.1 X.Gm (secM X x w τ *ᵥ u) (secM X x w τ *ᵥ v) = hermC τ.1 X.Gm u v := by sorry
