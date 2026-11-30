-- Prove2me | Theorems.hex_ab.hex_d0.Thm_P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__supported_9f1be87e9e51
-- name    : P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__supported_9f1be87e9e51
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:45.175771+00:00
-- url     : https://prove2.me/theorems/abd0d501-c958-5b6c-b6e6-f0e13fbd5b3b
-- title:
--   P2 M Formalism Main Notions Selection Lemmas Pf XX  supported 9f1be87e9e51: P2 M Formalism Main Notions Selection Lemmas Pf XX  supported 9f1be87e9e51
-- statement:
--   The P2 M Formalism Main Notions Selection Lemmas Pf XX  supported 9f1be87e9e51 construction uses the P2 M Formalism Main Notions Selection Lemmas Pf XX  supported 9f1be87e9e51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L283-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L283-L313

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
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K]

theorem P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__supported_9f1be87e9e51 (O : Type) [CommRing O] (F : Frames n' r) (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ)
    {x : SegRing O r K} (hx : x ∈ XX' O r K F j m th o) : x ∈ supported O (okVars F K j) := by sorry

alias «Formalism».«MainNotions».«SelectionLemmas».«Pf».«XX'_supported» := P2M_Formalism_MainNotions_SelectionLemmas_Pf_XX__supported_9f1be87e9e51
