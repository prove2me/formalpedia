-- Prove2me | Theorems.hex_7a.hex_ae.Thm_QReadingCap_proposition_2
-- name    : QReadingCap.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:59.861716+00:00
-- url     : https://prove2.me/theorems/7aae664e-55af-532b-ba4b-c99797b8b61f
-- title:
--   Proposition 2 — adaptive-to-non-adaptive reduction for environment-parametrized memory cells
-- statement:
--   Let $\{N^x\}$ be environment-parametrized with environment states $\{\theta^x_E\}$ and interaction channel $F_{B'E\to B}$ (finite dimensions). For every $n\ge1$, every finite message set $M$ and every valid adaptive strategy $J=(\rho_{R_1B'_1},A^1,\dots,A^{n-1},\{\Lambda^{\hat m}\})$ there is a POVM $\{\Gamma^{\hat m}_{E^n}\}_{\hat m\in M}$ on $E^{\otimes n}$, depending on the strategy only, with
--   $$\operatorname{Tr}\big[\Lambda^{\hat m}(N^{x_n}\circ A^{n-1}\circ\cdots\circ A^1\circ N^{x_1})(\rho)\big]=\operatorname{Tr}\Big[\Gamma^{\hat m}\bigotimes_{i=1}^n\theta^{x_i}_E\Big]$$
--   for every channel sequence $x^n\in X^n$ and every $\hat m$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - reading: the reader's memory registers written E_i in (V.2) (A^i_{E_iB_i→E_{i+1}B′_{i+1}}, ρ_{E_1B′_1}, Λ_{E_nB_n}) → the strategy's register R (Fin d), distinct from the environment E; reason: notation repair: they are the registers R_i of Definition 6
--   - encoding: (V.2) for the codewords x^n(m) of the protocol → for every x^n ∈ X^n; reason: the encoding of a protocol is an arbitrary function, so every sequence is a codeword of some protocol; equivalent
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Proposition 2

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

Proposition 2 (p. 7, (V.2)): for an environment-parametrized memory cell with environment
states {θ^x_E} and interaction channel F_{B′E→B}, "any quantum reading protocol as stated in
Definition 6, which uses an adaptive strategy J_{E_X}, can be simulated as a non-adaptive quantum
reading protocol, in the following sense: Tr{Λ^m̂ (E^{x_n(m)} ∘ A^{n−1} ∘ ⋯ ∘ A^1 ∘ E^{x_1(m)})(ρ)}
= Tr{Γ^m̂_{E^n} (⊗_{i=1}^n θ^{x_i(m)}_E)}, for some POVM {Γ^m̂_{E^n}}_{m̂∈M} that depends on J_{E_X}."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem proposition_2 {χ β' β γ : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (N : χ → WildeQIT.QChannel β' β) (θ : χ → Matrix γ γ ℂ)
    (hN : IsEnvParam (cellOfQChannels N) θ) (n d : ℕ) (hn : 1 ≤ n) {M : Type} [Fintype M]
    (S : Strategy (Fin d) β' β M) (hS : S.IsValid) :
    ∃ Γ : M → Matrix (Fin n → γ) (Fin n → γ) ℂ, IsPOVM Γ ∧
      ∀ (x : Fin n → χ) (m : M),
        outProb S (cellOfQChannels N) x m = (trProd (Γ m) (tensorState fun i => θ (x i))).re := by sorry

end QReadingCap
