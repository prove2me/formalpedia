-- Prove2me | Theorems.hex_bf.hex_05.Thm_GlobalTheory_PullbackColumn_expS_pow
-- name    : GlobalTheory.PullbackColumn.expS_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T00:26:38.031802+00:00
-- url     : https://prove2.me/theorems/bf05ddca-62c0-4a5b-ad1e-187838403f8b
-- title:
--   Pullback Column: exp S pow
-- statement:
--   The Pullback Column construction uses the exp S pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NabValPullbackMonomial.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NabValPullbackMonomial.lean#L16-L22

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_6d.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_NabTrans
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PullbackColumn
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.PullbackColumn.expS_pow [Algebra ℚ k] {n : ℕ} (g : PS k n d) (hg : constantCoeff g = 0) (m : ℕ) :
    FB.expS k g ^ m = FB.expS k ((m : k) • g) := by sorry
