-- Prove2me | Theorems.hex_a6.hex_a4.Thm_EntPurification_footnote_2
-- name    : EntPurification.footnote_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:17.628697+00:00
-- url     : https://prove2.me/theorems/a6a439f8-ca8d-5c72-b489-4d9f19c6d347
-- title:
--   Footnote 2: $I_c$ of a pure state equals its entanglement; $k$ EPR pairs have $I_q=2k$, $I_c=k$
-- statement:
--   For every pure bipartite state $|\psi\rangle$, $I_c(|\psi\rangle\langle\psi|)=E(\psi)=S(\mathrm{Tr}_A|\psi\rangle\langle\psi|)$. For $k$ EPR pairs $|\Psi_0\rangle^{\otimes k}$ (Alice holding the first qubit of each), $I_q=2k$ and $I_c=k$.
--
--   Differences from the source:
--   - reading: footnote 2 proves Ic ≤ k for k EPR pairs; p. 6 states "Iq = 2k and Ic equal to k"; p. 7 uses "E ... which is equal to Ic(|ψ⟩⟨ψ|) (see footnote 2)" → Ic(|ψ⟩⟨ψ|) = E(ψ) for every unit vector ψ, and Iq = 2k ∧ Ic = k for |Ψ₀⟩^{⊗k}; reason: the footnote is cited on p. 7 for the general pure-state equality; both directions are claimed in the text
--   - encoding: max over local measurements M_A, M_B (Eq. (21)) → Ic: sSup over POVMs with finite outcome sets Fin k, Fin l; reason: the set of values is nonempty and bounded above (by Iq); max vs sup is the attainment question, not used
--   - encoding: ρ^{⊗n} on (H_A ⊗ H_B)^{⊗n}, Alice holding all A factors → tensorPow ρ n on (Fin n → A) × (Fin n → B), entries ∏ᵢ ρ_{(xᵢ,yᵢ),(x′ᵢ,y′ᵢ)}; reason: the standing grouping of Alice's copies (Eqs. (1)-(3)); a reordering of tensor factors
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Footnote 2 (Ic of a pure state equals its entanglement), p. 6

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Footnote 2 and Sec. III.A, p. 6.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Footnote 2** (p. 6) and the sentence it annotates. The classical mutual information of a
pure state equals its entanglement, `Ic(|ψ⟩⟨ψ|) = E(ψ) = S(Tr_A |ψ⟩⟨ψ|)` (as used in the proof of
Lemma 3, p. 7); in particular `k` EPR pairs `|Ψ₀⟩^{⊗k}` have `Iq = 2k` and `Ic = k`. -/
theorem footnote_2 :
    (∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (ψ : A × B → ℂ),
      IsUnitVec ψ → Ic (proj ψ) = entanglement ψ) ∧
    ∀ k : ℕ, Iq (tensorPow (proj bell0) k) = 2 * k ∧ Ic (tensorPow (proj bell0) k) = k := by sorry

end EntPurification
