-- Prove2me | Theorems.hex_4a.hex_b7.Thm_GlobalTheory_MomOne_TorsionReduction_torsion_integral_and_distinct
-- name    : GlobalTheory.MomOne.TorsionReduction.torsion_integral_and_distinct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:08:23.048149+00:00
-- url     : https://prove2.me/theorems/4ab756a0-2b60-48f1-a285-99ac55e2bb4f
-- title:
--   Torsion Reduction: torsion integral and distinct
-- statement:
--   The Torsion Reduction construction uses the torsion integral and distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L415-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L415-L451

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
open Classical

theorem GlobalTheory.MomOne.TorsionReduction.torsion_integral_and_distinct (q : ℕ) [Fact q.Prime] (M : Mdl q) (N : ℕ) (hM : M.Ok)
    (hN : Nat.Coprime N q) :
    (∀ p : ℂ, (N : ℂ) * p ∈ M.L.lattice → p ∉ M.L.lattice → ‖M.ι (M.x p)‖ ≤ 1) ∧
    ∀ p p' : ℂ, (N : ℂ) * p ∈ M.L.lattice → (N : ℂ) * p' ∈ M.L.lattice → p ∉ M.L.lattice →
      p' ∉ M.L.lattice → p + p' ∉ M.L.lattice → p - p' ∉ M.L.lattice →
      ‖M.ι (M.x p) - M.ι (M.x p')‖ = 1 := by sorry
