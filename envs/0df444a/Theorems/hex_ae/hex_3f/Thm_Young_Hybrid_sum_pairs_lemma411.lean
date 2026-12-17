-- Prove2me | Theorems.hex_ae.hex_3f.Thm_Young_Hybrid_sum_pairs_lemma411
-- name    : Young.Hybrid.sum_pairs_lemma411
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.080551+00:00
-- url     : https://prove2.me/theorems/ae3f1f75-0c1d-5274-8305-926907408724
-- title:
--   Lemma 4.11
-- statement:
--   **Lemma 4.11** (re-indexing form), for an arbitrary kernel $F$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairDecomp`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairDecomp.lean#L94-L136

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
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
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_pairs_lemma411 (k : ℕ) (hk : k ≠ 0) (𝒬 : Finset ℕ) (h0 : 0 ∉ 𝒬)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ) :
    ∑ q₁ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ 𝒬, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂ =
    ∑ o ∈ (𝒬 ×ˢ 𝒬).image (fun x ↦ outer x.1 x.2),
      ∑ x ∈ (Icc 1 (𝒬.sup id) ×ˢ Icc 1 (𝒬.sup id)).filter (validInner 𝒬 𝒬 o),
        ∑ χ₁' : DirichletCharacter ℂ x.1, ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1),
          ∑ χ₂' : DirichletCharacter ℂ x.2, ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
            ∑ r' ∈ o.2.2.2.2.divisors.attach, pairAvgD o.2.2.2.2 (fun ν₁ ν₂ ↦
              ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
                F (x.1 * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                  (x.2 * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2) r' r'.2 := by sorry
