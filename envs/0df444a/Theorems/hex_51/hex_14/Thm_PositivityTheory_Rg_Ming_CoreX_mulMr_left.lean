-- Prove2me | Theorems.hex_51.hex_14.Thm_PositivityTheory_Rg_Ming_CoreX_mulMr_left
-- name    : PositivityTheory.Rg.Ming.CoreX.mulMr_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:02:29.41431+00:00
-- url     : https://prove2.me/theorems/51141f64-bba2-5cdc-9279-76cd26ab93dc
-- title:
--   Core X: mul Mr left
-- statement:
--   The Core X construction uses the mul Mr left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L184-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L184-L188

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r j : ℕ}

theorem PositivityTheory.Rg.Ming.CoreX.mulMr_left (hjr : j ≤ r) (w c : k) (L : 𝓀[k] → 𝒪[k])
    (ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) (x : Matrix (Fin n) (Fin r) k) (i : Fin n) (a : Fin j) :
    (x * Mr j w c L ρ) i (Fin.castLE hjr a) = x i (Fin.castLE hjr a) := by sorry
