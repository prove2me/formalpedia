-- Prove2me | Theorems.hex_6a.hex_83.Thm_Young_Hybrid_pairs_bound
-- name    : Young.Hybrid.pairs_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:39.401862+00:00
-- url     : https://prove2.me/theorems/6a83ea14-55c5-5aff-884c-3d878a132f0d
-- title:
--   All pairs, by outer tuples
-- statement:
--   **All pairs, by outer tuples.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Glue411`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Glue411.lean#L294-L342

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_76.hex_73.Def_Young_Hybrid_Glue411
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_f9.hex_a1.Def_Young_Hybrid_PairAvgBound
import Definitions.hex_1d.hex_4b.Def_Young_Hybrid_PairDecomp
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {k : ℕ}
open scoped Classical

theorem Young.Hybrid.pairs_bound (hk : k ≠ 0) (Qs : Finset ℕ) (h0 : 0 ∉ Qs)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ)
    (nrm : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ)
    (Bc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), CfgBound Qs o F nrm (Bc o)) :
    ‖∑ q₁ ∈ Qs, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ Qs, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂‖ ≤
      ∑ o ∈ (Qs ×ˢ Qs).image (fun x ↦ outer x.1 x.2), ∑ r' ∈ o.2.2.2.2.divisors,
        ∑ k' ∈ k.divisors, (#r'.divisors : ℝ) * (#k'.divisors : ℝ) * Bc o r' k' *
          Real.sqrt (∑ ν, ∑ θ, cfgN₁ Qs o nrm ν θ) * Real.sqrt (∑ ν, ∑ θ, cfgN₂ Qs o nrm ν θ) := by sorry
