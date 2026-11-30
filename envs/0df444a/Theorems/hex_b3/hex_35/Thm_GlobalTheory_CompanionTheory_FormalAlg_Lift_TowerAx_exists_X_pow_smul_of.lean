-- Prove2me | Theorems.hex_b3.hex_35.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_exists_X_pow_smul_of
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.exists_X_pow_smul_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:55:50.179762+00:00
-- url     : https://prove2.me/theorems/b3351fb7-7ffc-500e-9081-e08cd7c778fa
-- title:
--   Tower Ax: exists X pow smul of
-- statement:
--   The Tower Ax construction uses the exists X pow smul of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsUniformKernel.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsUniformKernel.lean#L16-L36

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_65.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsUniformKernel
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res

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
open GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.exists_X_pow_smul_of {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ}
    {ρ : Fin g → R} {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)]
    [∀ e t S, Module R (T e t S)] {res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S'}
    {p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S} {mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S}
    (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S) fun j t => mm j e t S)
    (H : TowerAx ρ res p mm) (S : Finset ι) (j : ι) (k : ℕ) :
    ∀ (e : ℕ) (t : ℤ) (a : Ks p e t S), ∃ (t' : ℤ) (b : Ks p e t' S),
      (MvPolynomial.X j : MvPolynomial ι (MvPolynomial (Fin g) R)) ^ k • (H.ops hc S).of e t a =
        (H.ops hc S).of e t' b ∧
      (MvPolynomial.X j : MvPolynomial ι R) ^ k • GrSum.of (hc (e + 1) S) t (a : T (e + 1) t S) =
        GrSum.of (hc (e + 1) S) t' (b : T (e + 1) t' S) := by sorry
