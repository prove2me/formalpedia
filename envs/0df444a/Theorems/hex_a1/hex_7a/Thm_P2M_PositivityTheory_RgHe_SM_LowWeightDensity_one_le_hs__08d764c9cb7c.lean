-- Prove2me | Theorems.hex_a1.hex_7a.Thm_P2M_PositivityTheory_RgHe_SM_LowWeightDensity_one_le_hs__08d764c9cb7c
-- name    : P2M_PositivityTheory_RgHe_SM_LowWeightDensity_one_le_hs__08d764c9cb7c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:12:43.643262+00:00
-- url     : https://prove2.me/theorems/a17a4d16-423e-54b6-b555-a183996e0ea2
-- title:
--   P2 M Positivity Theory Rg He SM Low Weight Density one le hs  08d764c9cb7c: P2 M Positivity Theory Rg He SM Low Weight Density one le hs  08d764c9cb7c
-- statement:
--   The P2 M Positivity Theory Rg He SM Low Weight Density one le hs  08d764c9cb7c construction uses the P2 M Positivity Theory Rg He SM Low Weight Density one le hs  08d764c9cb7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/LowWeightDensity.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/LowWeightDensity.lean#L181-L182

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_23.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_LowWeightDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM PositivityTheory.RgHe.SM.LowWeightDensity
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC

theorem P2M_PositivityTheory_RgHe_SM_LowWeightDensity_one_le_hs__08d764c9cb7c {m : ℕ} {ε : Fin m → Bool} (g : UJ ε) (j : Fin m) : 1 ≤ hs (um g) := by sorry

alias «PositivityTheory».«RgHe».«SM».«LowWeightDensity».«one_le_hs'» := P2M_PositivityTheory_RgHe_SM_LowWeightDensity_one_le_hs__08d764c9cb7c
