-- Prove2me | Theorems.hex_9e.hex_dd.Thm_GlobalTheory_T_det_unitaryChartSectionConjugatedMatrix
-- name    : GlobalTheory.T.det_unitaryChartSectionConjugatedMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:36.302571+00:00
-- url     : https://prove2.me/theorems/9edd2744-bdf3-466d-b416-a54c88b3f0d7
-- title:
--   T: det unitary Chart Section Conjugated Matrix
-- statement:
--   The T construction uses the det unitary Chart Section Conjugated Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetUnitaryChartSectionConjugatedMatrixStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetUnitaryChartSectionConjugatedMatrixStatement.lean#L8-L9

import Mathlib
import Definitions.hex_29.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetUnitaryChartSectionConjugatedMatrix
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_70.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetUnitaryChartSectionConjugatedMatrixStatement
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

theorem GlobalTheory.T.det_unitaryChartSectionConjugatedMatrix : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ {w : V (nd X)}, cpt X x w ∈ X.dom → ∀ τ : X.Ψ, (secM X x w τ).det = 1 := by sorry
