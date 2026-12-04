-- Prove2me | Theorems.hex_99.hex_f1.Thm_P2M_PositivityTheory_RgHe_SM_hs_inv__a6cebec93243
-- name    : P2M_PositivityTheory_RgHe_SM_hs_inv__a6cebec93243
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:05:20.599129+00:00
-- url     : https://prove2.me/theorems/99f17724-dc5c-5576-b6b6-8e70a7319825
-- title:
--   P2 M Positivity Theory Rg He SM hs inv  a6cebec93243: P2 M Positivity Theory Rg He SM hs inv  a6cebec93243
-- statement:
--   The P2 M Positivity Theory Rg He SM hs inv  a6cebec93243 construction uses the P2 M Positivity Theory Rg He SM hs inv  a6cebec93243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/ContinuousUmInv.lean#L38-L44

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_89.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_ContinuousUmInv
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
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC

theorem P2M_PositivityTheory_RgHe_SM_hs_inv__a6cebec93243 {m : ℕ} {ε : Fin m → Bool} (g : UJ ε) : hs (um g⁻¹) = hs (um g) := by sorry

alias «PositivityTheory».«RgHe».«SM».«hs_inv'» := P2M_PositivityTheory_RgHe_SM_hs_inv__a6cebec93243
