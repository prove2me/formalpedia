-- Prove2me | Theorems.hex_be.hex_5f.Thm_QReadingCap_zero_error_adaptive_advantage
-- name    : QReadingCap.zero_error_adaptive_advantage
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:02.424375+00:00
-- url     : https://prove2.me/theorems/be5f4f4b-214e-58da-87f6-84acbe4b4e7e
-- title:
--   Zero-error adaptive advantage (Section VII-A) — $Z(\mathcal B_X)\ge\frac12$ but $Z_{\text{non-adaptive}}(\mathcal B_X)=0$
-- statement:
--   For the memory cell $\mathcal B_X=\{\mathcal M^1,\mathcal M^2\}$ of (VII.1)–(VII.6) (two qubits to one qubit):
--   1. the zero-error quantum reading capacity with adaptive strategies is at least $\frac12$: $Z(\mathcal B_X)\ge\frac12$;
--   2. the zero-error non-adaptive quantum reading capacity is $0$.
--
--   Differences from the source:
--   - reading: zero-error capacity Z = 'the largest rate R such that there exists a zero-error reading protocol' (Definition 15) → zeroErrorCapacityOf: sSup in EReal of (1/n) log₂ m over protocols with success probability 1; reason: 'largest' read as supremum; clause 1 is witnessed by n = 2, m = 2 and both clauses also hold for the limit reading (BRIEF)
--   - reading: a zero-error protocol is an (n, R, ε) protocol with ε = 0 (Definition 14), although Definition 6 asks ε ∈ (0,1) → success probability ≥ 1 (so every message is decoded with probability 1); reason: the definition's intent
--   - encoding: alphabet X = {1, 2} → Fin 2 with 0 ↦ M¹, 1 ↦ M²; reason: relabelling
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - encoding: capacity = supremum (infimum) of a set of real rates → sSup / sInf of the rate set in EReal (sInf ∅ = ⊤); reason: Lean convention avoiding the junk values of sSup/sInf on ℝ; same values
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Zero-error adaptive advantage (Section VII-A)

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

Section VII-A (pp. 15–16): "the zero-error quantum reading capacity of the memory cell B_X is
bounded from below by 1/2 whereas the zero-error non-adaptive quantum reading capacity is equal to
zero." (B_X = {M¹, M²} of (VII.1)–(VII.6).)
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem zero_error_adaptive_advantage :
    ((1 / 2 : ℝ) : EReal) ≤ zeroErrorReadingCapacity sec7Cell ∧
      zeroErrorNonAdaptiveReadingCapacity sec7Cell = 0 := by sorry

end QReadingCap
