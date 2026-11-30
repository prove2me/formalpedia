-- Prove2me | Theorems.hex_97.hex_55.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MomentCombSplitting_goodLift_smul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodLift_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:09.891728+00:00
-- url     : https://prove2.me/theorems/97557305-fc0c-54e7-ab01-74d2de0d07d7
-- title:
--   Moment Comb Splitting: good Lift smul
-- statement:
--   The Moment Comb Splitting construction uses the good Lift smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/MomentCombSplitting.lean#L158-L170

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting

theorem GlobalTheory.IndefiniteRowSideFullHecke.MomentCombSplitting.goodLift_smul (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (N₀ s n : ℕ)
    (A : Matrix (Fin N') (Fin N) D.host.E) (h : AdmLift D lam cc δ L L' n A) :
    GoodLift D lam cc δ L L' N₀ n (((N₀ * s : ℕ) : D.host.E) • A) := by sorry
