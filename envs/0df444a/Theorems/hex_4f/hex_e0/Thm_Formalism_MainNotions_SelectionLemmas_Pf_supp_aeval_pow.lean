-- Prove2me | Theorems.hex_4f.hex_e0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_supp_aeval_pow
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.supp_aeval_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:06:19.389051+00:00
-- url     : https://prove2.me/theorems/4fe085b0-dc4a-510b-8d7e-9a826b1c04b2
-- title:
--   Pf: supp aeval pow
-- statement:
--   The Pf construction uses the supp aeval pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L53-L62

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.supp_aeval_pow (g : σ → τ) (e : σ → ℕ) (x : MvPolynomial σ R) {m' : τ →₀ ℕ}
    (hm' : m' ∈ (aeval (fun v => (X (g v) : MvPolynomial τ R) ^ e v) x).support) :
    ∃ m ∈ x.support, m' = imgMon g e m := by sorry
