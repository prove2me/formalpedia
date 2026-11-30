-- Prove2me | Theorems.hex_94.hex_f4.Thm_GlobalTheory_T_isotypicProjector_mem_isotypicPart_explicit
-- name    : GlobalTheory.T.isotypicProjector_mem_isotypicPart_explicit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:23:53.914004+00:00
-- url     : https://prove2.me/theorems/94f4eb39-2a30-49f1-b85e-e9d350106775
-- title:
--   T: isotypic Projector mem isotypic Part explicit
-- statement:
--   The T construction uses the isotypic Projector mem isotypic Part explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemIsotypicPartExplicitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemIsotypicPartExplicitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicit
import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotypicProjector_mem_isotypicPart_explicit : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι) (Δ : Descent P) (c : ZMod e) (v : Vec K a ι), GlobalTheory.CokerL.isoProj Δ c v ∈ Δ.isotypic c := by sorry
