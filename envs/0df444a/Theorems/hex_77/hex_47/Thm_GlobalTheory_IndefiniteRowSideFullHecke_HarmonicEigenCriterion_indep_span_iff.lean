-- Prove2me | Theorems.hex_77.hex_47.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HarmonicEigenCriterion_indep_span_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.indep_span_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:28.422333+00:00
-- url     : https://prove2.me/theorems/7747d13d-7168-41bf-8ffe-b1bda408a998
-- title:
--   Harmonic Eigen Criterion: indep span iff
-- statement:
--   The Harmonic Eigen Criterion construction uses the indep span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicFixedCard.lean#L110-L120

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
variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HarmonicEigenCriterion.indep_span_iff (W : Submodule k V) (v : ι → V) :
    (LinearIndependent k v ∧ Submodule.span k (Set.range v) = W) ↔
      ∃ b : Module.Basis ι k W, ∀ i, (b i : V) = v i := by sorry
