-- Prove2me | Theorems.hex_ba.hex_b4.Thm_Formalism_MainNotions_SelectionLemmas_Pf_supp_prod_bound
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.supp_prod_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:45:49.56178+00:00
-- url     : https://prove2.me/theorems/bab407ca-5125-5cba-aae2-3cd18a09efcc
-- title:
--   Pf: supp prod bound
-- statement:
--   The Pf construction uses the supp prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L20-L40

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {σ τ R : Type*} [CommRing R]

theorem Formalism.MainNotions.SelectionLemmas.Pf.supp_prod_bound {ι : Type*} (w : (σ →₀ ℕ) →+ ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) (b : ι → ℝ)
    (h : ∀ j ∈ s, ∀ m ∈ (f j).support, (w m : ℝ) ≤ b j) :
    ∀ m ∈ (∏ j ∈ s, f j).support, (w m : ℝ) ≤ ∑ j ∈ s, b j := by sorry
