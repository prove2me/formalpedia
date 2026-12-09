-- Prove2me | Theorems.hex_7b.hex_e2.Thm_DupuisDecoupling_Coding_theorem_2_5
-- name    : DupuisDecoupling.Coding.theorem_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:53.836314+00:00
-- url     : https://prove2.me/theorems/7be2fb7f-5b4c-5fe1-aa1d-5d8d818c3f67
-- title:
--   Theorem 2.5: every rate $R<I(A\rangle C)_\rho$, $\rho^{AC}=\mathcal N(\sigma)$, is achievable for quantum data transmission
-- statement:
--   Let $\mathcal N^{A'\to C}$ be a quantum channel, $\sigma^{AA'}$ a pure state with $A'\cong A$, and $\rho^{AC}=\mathcal N^{A'\to C}(\sigma)$. Then every rate $R$ with $0\le R<I(A\rangle C)_\rho$ is achievable for the transmission of quantum data through $\mathcal N$ in the sense of Definition 2.17: there are $(n,R)$-codes with $\|\mathcal D_n\circ\mathcal N^{\otimes n}\circ\mathcal E_n-\mathbb I^M\|_\diamond\to0$.
--
--   Differences from the source:
--   - encoding: a quantum channel N^{A′→C} and N(σ) = (𝕀^A ⊗ N)(σ^{AA′}) → a Kraus family N : WildeQIT.QChannel a' c and onSecond N.apply (ketbra s); reason: Choi-Kraus: Kraus families are exactly the CPTP maps; onSecond applies N to the A′ blocks
--   - encoding: pure state σ^{AA′} with A′ ≅ A → σ = |s⟩⟨s| for a unit vector s on a × a', Fintype.card a' = Fintype.card a; reason: a pure state is the projector onto a unit vector; isomorphic systems are systems of equal dimension
--   - reading: encoding and decoding superoperators of a code (Definitions 2.16, p. 51) → encoders and decoders are channels (CPTP, WildeQIT.QChannel); reason: the proof of Theorem 3.15 produces an isometric encoder and a CPTP decoder (pp. 52-53); with merely CP (trace non-increasing) decoders the criterion admits post-selection: the erasure channel with erasure probability p > 1/2 composed with Y ↦ (1−p)⁻¹PYP is exactly the identity, although its quantum capacity is 0. CPTP codes are the standard notion, and achievability with CPTP codes implies achievability with CP codes
--   - encoding: systems of dimension 2^{nR} (2^{nQ}, 2^{nE}) → dimension ⌊2^{nR}⌋ (codeDim n R); reason: 2^{nR} is not an integer in general; ⌊2^{nR}⌋ ≥ 1 for R ≥ 0 and has the same exponential rate, so every rate statement is unchanged
--   - encoding: ‖·‖⋄ of Definition 2.3: max over states on A ⊗ A′ (A′ ≅ A) of ‖(Φ ⊗ 𝕀)(σ)‖₁ → the published WildeQIT.diamondNorm: sup over all reference dimensions and states of the unhalved trace distance of (id ⊗ N)(ρ) and (id ⊗ M)(ρ); reason: for a difference of channels a reference of dimension |A| attains the supremum, so both are the same number; both unhalved
--   - encoding: any rate R (M a 2^{nR}-dimensional system) → hypothesis 0 ≤ R; reason: a 2^{nR}-dimensional system requires R ⩾ 0; excludes only meaningless negative rates
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 2.5, p. 25

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy
import Definitions.hex_38.hex_ce.Def_DupuisDecoupling_Coding_Codes

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Theorem 2.5,
p. 25 (PDF 37); achievability as in Definitions 2.16-2.17, p. 23 (PDF 35).

"Theorem 2.5. Let N^{A′→C} be a quantum channel, let σ^{AA′} be any pure state with A′ ≅ A, and
let ρ^{AC} = N^{A′→C}(σ). Then, any rate R < I(A⟩C)_ρ is achievable for the transmission of
quantum data through N."

`σ^{AA′} = |s⟩⟨s|`, `|A′| = |A|`, `ρ^{AC} = (𝕀^A ⊗ N)(σ)`. Rates are nonnegative (`M` is a
`2^{nR}`-dimensional system).
-/

open Matrix

namespace DupuisDecoupling.Coding

/-- **Theorem 2.5.** For a channel `N : A′ → C`, a pure `σ^{AA′}` with `|A′| = |A|` and
`ρ^{AC} = N(σ)`, every rate `0 ⩽ R < I(A⟩C)_ρ` is achievable (Definition 2.17, diamond norm). -/
theorem theorem_2_5 {a a' c : Type} [Fintype a] [DecidableEq a] [Fintype a'] [DecidableEq a']
    [Fintype c] [DecidableEq c] (N : WildeQIT.QChannel a' c) (s : a × a' → ℂ) (hs : IsUnitVec s)
    (hdim : Fintype.card a' = Fintype.card a) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : R < coherentInfo (onSecond N.apply (ketbra s))) :
    IsAchievableRate N R := by sorry

end DupuisDecoupling.Coding
