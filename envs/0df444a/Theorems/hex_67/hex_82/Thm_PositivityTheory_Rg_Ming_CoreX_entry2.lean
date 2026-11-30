-- Prove2me | Theorems.hex_67.hex_82.Thm_PositivityTheory_Rg_Ming_CoreX_entry2
-- name    : PositivityTheory.Rg.Ming.CoreX.entry2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:45.748062+00:00
-- url     : https://prove2.me/theorems/6782c498-323d-5769-91ac-53d8fbef1b25
-- title:
--   Core X: entry2
-- statement:
--   The Core X construction uses the entry2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L235-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean#L235-L241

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

theorem PositivityTheory.Rg.Ming.CoreX.entry2 {c ϖ : kˣ}
    (hU : ∀ y : 𝒪[k], valuation k (y : k) ≤ valuation k (ϖ : k) ↔ IsLocalRing.residue 𝒪[k] y = 0)
    (y τ : 𝒪[k]) (ρ0 : 𝓀[k]) (hy : IsLocalRing.residue 𝒪[k] y = ρ0) :
    valuation k ((c : k) * y + (c : k) * τ) ≤ valuation k (c : k) * valuation k (ϖ : k) ↔
      ρ0 = -IsLocalRing.residue 𝒪[k] τ := by sorry
