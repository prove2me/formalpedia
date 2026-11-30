-- Prove2me | Theorems.hex_c1.hex_71.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_grSum_semilift
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_grSum_semilift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:16.302208+00:00
-- url     : https://prove2.me/theorems/c171b87a-cc2b-58c0-a84a-37379ee3eef8
-- title:
--   Lift: exists gr Sum semilift
-- statement:
--   The Lift construction uses the exists gr Sum semilift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsKernelLift.lean#L14-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsKernelLift.lean#L14-L40

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_bf.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsKernelLift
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

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_grSum_semilift {ι : Type} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {A : ℤ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {x : ι → ∀ n, A n →ₗ[R] A (n + 1)} (hx : OperatorsCommute x)
    {N : Type} [AddCommGroup N] [Module (MvPolynomial ι R') N] (φ : ∀ n, A n →+ N)
    (hr : ∀ n (r : R) (a : A n),
      φ n (r • a) = (MvPolynomial.C (f r) : MvPolynomial ι R') • φ n a)
    (hX : ∀ i n (a : A n),
      φ (n + 1) (x i n a) = (MvPolynomial.X i : MvPolynomial ι R') • φ n a) :
    ∃ Φ : GrSum hx →+ N, (∀ n a, Φ (GrSum.of hx n a) = φ n a) ∧
      ∀ (q : MvPolynomial ι R) (u : GrSum hx), Φ (q • u) = (MvPolynomial.map f q) • Φ u := by sorry
