-- Prove2me | Theorems.hex_75.hex_40.Thm_PositivityTheory_ThKCT_So_fil_fin
-- name    : PositivityTheory.ThKCT.So.fil_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:01.538913+00:00
-- url     : https://prove2.me/theorems/7540b5ae-b21a-5f77-a9cf-1f698808bf34
-- title:
--   So: fil fin
-- statement:
--   The So construction uses the fil fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinAn.lean#L19-L23

import Mathlib
import Definitions.hex_74.hex_85.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_PolynomialFunctionalEvalContinuous
import Definitions.hex_96.hex_b3.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.So
open PositivityTheory.ThKOwn.KPol
open scoped SchwartzMap LineDeriv
variable {S ι : Type} [AddCommGroup S] [Module ℂ S]

theorem PositivityTheory.ThKCT.So.fil_fin [Finite ι] (P : Submodule ℂ S) [FiniteDimensional ℂ P] (D : ι → S →ₗ[ℂ] S) (m : ℕ) :
    FiniteDimensional ℂ (fil P D m) := by sorry
