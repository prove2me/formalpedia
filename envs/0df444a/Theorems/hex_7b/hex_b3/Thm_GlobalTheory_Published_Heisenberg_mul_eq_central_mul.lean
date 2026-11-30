-- Prove2me | Theorems.hex_7b.hex_b3.Thm_GlobalTheory_Published_Heisenberg_mul_eq_central_mul
-- name    : GlobalTheory.Published.Heisenberg.mul_eq_central_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T18:57:09.018786+00:00
-- url     : https://prove2.me/theorems/7bb3fea6-2356-483c-b399-73024302b177
-- title:
--   Heisenberg: mul eq central mul
-- statement:
--   The Heisenberg construction uses the mul eq central mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/PlaneFormNondegenerate.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/PlaneFormNondegenerate.lean#L41-L45

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfPowClose
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_PlaneFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.Heisenberg
variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] {B : LinearMap.BilinForm F W}

theorem GlobalTheory.Published.Heisenberg.mul_eq_central_mul (h2 : (2 : F) ≠ 0) (hB : B.IsAlt) (g h : Heisenberg B) :
    g * h = (⟨0, B g.vec h.vec⟩ : Heisenberg B) * (h * g) := by sorry
