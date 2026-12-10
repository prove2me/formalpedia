-- Prove2me | Theorems.hex_bb.hex_70.Thm_GlobalTheory_PolFan_ConeSub_eq_zero_of_self_eq_zero
-- name    : GlobalTheory.PolFan.ConeSub.eq_zero_of_self_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:43:47.610557+00:00
-- url     : https://prove2.me/theorems/bb706bb3-cb66-53d0-954e-baa50604bd2d
-- title:
--   Cone Sub: eq zero of self eq zero
-- statement:
--   The Cone Sub construction uses the eq zero of self eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonnegSumSmulIntBilinFormToRealMemPsdCone.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonnegSumSmulIntBilinFormToRealMemPsdCone.lean#L11-L22

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.ConeSub

theorem GlobalTheory.PolFan.ConeSub.eq_zero_of_self_eq_zero {X : Type} [AddCommGroup X] (γ : LinearMap.BilinForm ℤ X)
    (hs : ∀ y z, γ y z = γ z y) (hp : ∀ y, 0 ≤ γ y y) {u : X} (hu : γ u u = 0) (w : X) : γ u w = 0 := by sorry
