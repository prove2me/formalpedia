-- Prove2me | Theorems.hex_aa.hex_ea.Thm_GlobalTheory_PolFan_OrbMark_pullAdd_injective
-- name    : GlobalTheory.PolFan.OrbMark.pullAdd_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:33:19.466025+00:00
-- url     : https://prove2.me/theorems/aaeafc9d-2ecf-57b2-a8c0-602914f08804
-- title:
--   Orb Mark: pull Add injective
-- statement:
--   The Orb Mark construction uses the pull Add injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullAddInjective.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullAddInjective.lean#L15-L19

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem GlobalTheory.PolFan.OrbMark.pullAdd_injective {f : X →+ Y} (hf : Function.Surjective f) : Function.Injective (pullAdd f) := by sorry
