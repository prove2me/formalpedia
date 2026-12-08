-- Prove2me | Theorems.hex_49.hex_05.Thm_QReadingCap_lemma_3
-- name    : QReadingCap.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:24.164242+00:00
-- url     : https://prove2.me/theorems/49059323-2938-579e-81bf-ed50ff89f0e3
-- title:
--   Lemma 3 — $\log_2|\mathcal M|\le\sup_{p_{X^n}}\inf_{\hat\theta}D^\varepsilon_h(\theta_{X^nE^n}\|\hat\theta_{X^nE^n})$
-- statement:
--   Let $\{N^x\}$ be environment-parametrized with environment states $\{\theta^x_E\}$ (finite dimensions), $n\ge1$, $\varepsilon\in(0,1)$, and consider a reading protocol with $n$ calls, $|\mathcal M|=m\ge1$ messages (any encoding, any adaptive strategy) and average success probability at least $1-\varepsilon$. Then
--   $$\log_2|\mathcal M|\le\sup_{p_{X^n}}\inf_{\hat\theta}D^\varepsilon_h(\theta_{X^nE^n}\|\hat\theta_{X^nE^n}),$$
--   with $\theta_{X^nE^n}=\sum_{x^n}p(x^n)|x^n\rangle\langle x^n|\otimes\bigotimes_i\theta^{x_i}_E$, $\hat\theta_{X^nE^n}=\sum_{x^n}p(x^n)|x^n\rangle\langle x^n|\otimes\hat\theta_E^{\otimes n}$, the infimum over states $\hat\theta_E$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - encoding: sup_{p_{X^n}} inf_θ̂ D^ε_h → ⨆ over probability vectors on Fin n → χ, ⨅ over states θ̂, in EReal; reason: D^ε_h can be +∞; EReal keeps the value
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Lemma 3

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
import Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
import Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3.

Lemma 3 (p. 7, (V.9)–(V.11)): "The following bound holds for an (n, R, ε) reading protocol that
uses an environment-parametrized memory cell with associated environment states {θ^x_E}_{x∈X}, as
stated in Definition 3: log₂|M| = nR ≤ sup_{p_{X^n}} inf_{θ̂} D^ε_h(θ_{X^nE^n} ‖ θ̂_{X^nE^n}), where
θ_{X^nE^n} := Σ_{x^n} p_{X^n}(x^n)|x^n⟩⟨x^n| ⊗ θ^{x^n}_{E^n}, θ̂_{X^nE^n} := Σ_{x^n} p_{X^n}(x^n)
|x^n⟩⟨x^n| ⊗ θ̂^{⊗n}_E, and θ^{x^n}_{E^n} = ⊗_{i=1}^n θ^{x_i}_E."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem lemma_3 {χ β' β γ : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (N : χ → WildeQIT.QChannel β' β) (θ : χ → Matrix γ γ ℂ)
    (hN : IsEnvParam (cellOfQChannels N) θ) (n d m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (S : Strategy (Fin d) β' β (Fin m)) (hS : S.IsValid)
    (enc : Fin m → Fin n → χ) (hsucc : 1 - ε ≤ succProb S (cellOfQChannels N) enc) :
    ((Real.logb 2 m : ℝ) : EReal) ≤
      ⨆ (p : (Fin n → χ) → ℝ) (_ : IsProb p), ⨅ (θh : Matrix γ γ ℂ) (_ : IsState θh),
        hypTest ε (cqState p fun xs => tensorState fun i => θ (xs i))
          (cqState p fun _ => tensorState fun _ => θh) := by sorry

end QReadingCap
