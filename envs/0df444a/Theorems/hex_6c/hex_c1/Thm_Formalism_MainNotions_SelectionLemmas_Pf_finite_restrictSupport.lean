-- Prove2me | Theorems.hex_6c.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_finite_restrictSupport
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.finite_restrictSupport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:56.343831+00:00
-- url     : https://prove2.me/theorems/6cc17aa0-b258-5adb-a1bc-8b0e8ca5dc8a
-- title:
--   Pf: finite restrict Support
-- statement:
--   The Pf construction uses the finite restrict Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean#L106-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/Coarse.lean#L106-L120

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.finite_restrictSupport (Fd : Type) [Field Fd] (σ : Type) (s : Set (σ →₀ ℕ)) (hs : s.Finite) :
    Module.Finite Fd (restrictSupport Fd s : Submodule Fd (MvPolynomial σ Fd)) := by sorry
