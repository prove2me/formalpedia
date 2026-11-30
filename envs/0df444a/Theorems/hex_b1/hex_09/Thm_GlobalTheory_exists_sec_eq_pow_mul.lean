-- Prove2me | Theorems.hex_b1.hex_09.Thm_GlobalTheory_exists_sec_eq_pow_mul
-- name    : GlobalTheory.exists_sec_eq_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:25:46.879376+00:00
-- url     : https://prove2.me/theorems/b1099b34-a44a-4a79-9fa0-79b82fcd901d
-- title:
--   Global Theory: exists sec eq pow mul
-- statement:
--   The Global Theory construction uses the exists sec eq pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L102-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/ExistsSecNonzeroLocusEqBasicOpen.lean#L102-L192

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}

theorem GlobalTheory.exists_sec_eq_pow_mul [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (s : (lbPow L n).Sec)
    (t : ∀ J : PUnit → L.ι, Γ(X, nonzeroLocus s ⊓ powChart L J)) (ht : t ∈ secOn (lbPow L m) (nonzeroLocus s)) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∃ u : (lbPow L (m + n * k)).Sec, ∀ J,
      resG X (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J) (powFn u J) =
        resG X (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J) (powFn s J) ^ k * t J := by sorry
