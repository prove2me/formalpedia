-- Prove2me | Theorems.hex_8f.hex_56.Thm_GlobalTheory_KZ_LevelOneFrac_eventually_nhdsNE
-- name    : GlobalTheory.KZ.LevelOneFrac.eventually_nhdsNE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:23:48.78091+00:00
-- url     : https://prove2.me/theorems/8f565adc-654a-502d-b483-c3672c9ef401
-- title:
--   Level One Frac: eventually nhds NE
-- statement:
--   The Level One Frac construction uses the eventually nhds NE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L20-L27

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial

theorem GlobalTheory.KZ.LevelOneFrac.eventually_nhdsNE {P : ℂ → Prop} (h : ∀ᶠ w in codiscreteWithin Hs, P w) {z : ℂ} (hz : z ∈ Hs) :
    ∀ᶠ w in 𝓝[≠] z, P w := by sorry
