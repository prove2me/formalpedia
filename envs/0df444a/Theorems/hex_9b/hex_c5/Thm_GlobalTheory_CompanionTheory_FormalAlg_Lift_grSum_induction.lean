-- Prove2me | Theorems.hex_9b.hex_c5.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_grSum_induction
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.grSum_induction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:11.748481+00:00
-- url     : https://prove2.me/theorems/9bc5a68b-7a6a-57e8-a951-3bbb2a56c800
-- title:
--   Lift: gr Sum induction
-- statement:
--   The Lift construction uses the gr Sum induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsUniformCokernel.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsUniformCokernel.lean#L14-L18

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_05.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformCokernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.grSum_induction {ι R : Type*} [CommRing R] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] {x : ι → ∀ n, A n →ₗ[R] A (n + 1)} {hx : OperatorsCommute x}
    {C : GrSum hx → Prop} (m : GrSum hx) (h0 : C 0) (hof : ∀ n a, C (GrSum.of hx n a))
    (hadd : ∀ a b, C a → C b → C (a + b)) : C m := by sorry
