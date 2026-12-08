-- Prove2me | Theorems.hex_b8.hex_b2.Thm_QReadingCap_proposition_5
-- name    : QReadingCap.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:52.963181+00:00
-- url     : https://prove2.me/theorems/b8b25a06-2498-54df-b0db-083bdd57e395
-- title:
--   Proposition 5 — non-adaptive weak converse $C_{\text{non-adaptive}}(\mathcal S_X)\le\sup_{p_X,\varphi_{RB'}}I(XR;B)_\tau$, pure $\varphi$ with $R\cong B'$ suffice
-- statement:
--   For every memory cell $\{N^x_{B'\to B}\}$ of finite-dimensional channels:
--   1. $C_{\text{non-adaptive}}(\mathcal S_X)\le\sup_{p_X,\varphi_{RB'}}I(XR;B)_\tau$, $\tau_{XRB}=\sum_xp_X(x)|x\rangle\langle x|\otimes N^x(\varphi_{RB'})$, the supremum over every finite reference dimension, distribution and state;
--   2. this supremum equals the supremum over pure states $\varphi_{RB'}=|\psi\rangle\langle\psi|$ with $R\cong B'$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: non-adaptive strategies with idler R → idler Fin d of every dimension; reason: same instances
--   - reading: an (n, R ∓ δ, ε) code (Definitions 7, 9) → a protocol with n calls, m messages, (1/n) log₂ m ≥ R ∓ δ and success probability ≥ 1 − ε; reason: log₂|M| = n(R ∓ δ) exactly is rarely attainable (|M| an integer); the rate-at-least reading is the standard one (BRIEF reading)
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - encoding: H(ρ) = −Tr ρ log₂ ρ (bits, 0 log 0 = 0) → ent ρ = real value of the published DepolGaussian.vnEntropy (∑ −λ log₂ λ over a spectral decomposition, in [0, ∞]); reason: the entropy of every state used is finite, so the real value is exact
--   - reading: 'it suffices for φ_RB′ to be a pure state such that system R is isomorphic to system B′' → the two suprema are equal; reason: the claim that restricting to pure φ with R ≅ B′ does not change the supremum
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Proposition 5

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

Proposition 5 (p. 9, (V.38)–(V.39)): "The non-adaptive reading capacity of any quantum memory
cell S_X = {N^x_{B′→B}}_X is bounded from above as C_non-adaptive(S_X) ≤ sup_{p_X, φ_RB′} I(XR; B)_τ,
where τ_XRB = Σ_x p_X(x)|x⟩⟨x|_X ⊗ N^x_{B′→B}(φ_RB′), and it suffices for φ_RB′ to be a pure state
such that system R is isomorphic to system B′."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem proposition_5 {χ β' β : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β]
    (N : χ → WildeQIT.QChannel β' β) :
    nonAdaptiveReadingCapacity (cellOfQChannels N) ≤
        ⨆ (d : ℕ) (p : χ → ℝ) (_ : IsProb p) (φ : Matrix (Fin d × β') (Fin d × β') ℂ)
          (_ : IsState φ), ((mutualInfoXRgB (cqState p fun x => ampl (N x).apply φ) : ℝ) : EReal) ∧
      (⨆ (d : ℕ) (p : χ → ℝ) (_ : IsProb p) (φ : Matrix (Fin d × β') (Fin d × β') ℂ)
          (_ : IsState φ), ((mutualInfoXRgB (cqState p fun x => ampl (N x).apply φ) : ℝ) : EReal)) =
        ⨆ (p : χ → ℝ) (_ : IsProb p) (ψ : β' × β' → ℂ) (_ : ∑ i, ‖ψ i‖ ^ 2 = 1),
          ((mutualInfoXRgB (cqState p fun x => ampl (N x).apply (pure ψ)) : ℝ) : EReal) := by sorry

end QReadingCap
