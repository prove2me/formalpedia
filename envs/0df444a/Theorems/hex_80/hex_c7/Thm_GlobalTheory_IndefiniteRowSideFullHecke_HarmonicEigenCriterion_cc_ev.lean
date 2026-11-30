-- Prove2me | Theorems.hex_80.hex_c7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_cc_ev
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.cc_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:27:25.266007+00:00
-- url     : https://prove2.me/theorems/80c73a29-8ddb-4b8d-a944-e96d6f597b61
-- title:
--   Harmonic Eigen Criterion: cc ev
-- statement:
--   The Harmonic Eigen Criterion construction uses the cc ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L19-L28

import Mathlib
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicFixedCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion
variable {k : Type} [CommRing k] [Algebra ℚ k] {d n : ℕ}
omit [Algebra ℚ k]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.cc_ev {m : ℕ} {a : Fin m → Pt k n d} (ha : ∀ j i, constantCoeff (a j i) = 0)
    (f : PS k m d) : constantCoeff (ev a f) = constantCoeff f := by sorry
