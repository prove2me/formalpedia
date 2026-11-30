-- Prove2me | Theorems.hex_5b.hex_60.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_mulMap
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_mulMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:57:54.746839+00:00
-- url     : https://prove2.me/theorems/5b609bf5-ec64-5ecf-8e68-0ad35544ebcb
-- title:
--   Lift: exists mul Map
-- statement:
--   The Lift construction uses the exists mul Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsKernelLift.lean#L59-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutingOperatorsKernelLift.lean#L59-L84

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_bf.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingOperatorsKernelLift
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
variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R] {g : ℕ} {ρ : Fin g → R}
  {T : ℕ → ℤ → Finset ι → Type} [∀ e t S, AddCommGroup (T e t S)] [∀ e t S, Module R (T e t S)]
  {res : ∀ e t (S S' : Finset ι), S ⊆ S' → T e t S →ₗ[R] T e t S'}
  {p : ∀ e t S, T (e + 1) t S →ₗ[R] T e t S}
  {mm : ι → ∀ e t S, T e t S →ₗ[R] T e (t + 1) S}
variable (hc : ∀ e S, OperatorsCommute (ι := ι) (R := R) (A := fun t => T e t S)
  fun j t => mm j e t S)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_mulMap (H : TowerAx ρ res p mm) {e : ℕ} {r : R}
    (hr : r ∈ Ideal.span (Set.range ρ) ^ (e + 1)) {S : Finset ι} (hS : S.Nonempty) :
    ∃ Φ : GrSum (hc (e + 1) S) →+ H.Tot hc S,
      (∀ t y, Φ (GrSum.of (hc (e + 1) S) t y) =
        (H.ops hc S).of e t ⟨r • y, smul_mem_Ks H hS hr y⟩) ∧
      ∀ (q : MvPolynomial ι R) (u : GrSum (hc (e + 1) S)),
        Φ (q • u) = (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial (Fin g) R) q) • Φ u := by sorry
