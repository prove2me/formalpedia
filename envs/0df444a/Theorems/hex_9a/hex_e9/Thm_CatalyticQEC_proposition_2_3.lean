-- Prove2me | Theorems.hex_9a.hex_e9.Thm_CatalyticQEC_proposition_2_3
-- name    : CatalyticQEC.proposition_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:17.592923+00:00
-- url     : https://prove2.me/theorems/9ae93961-1779-5a46-9d4a-6542dfd07dc4
-- title:
--   Proposition 2.3 — distinct errors of S₀ satisfy u − u′ ∉ C₀ or u − u′ ∈ iso(C₀^⊥), with both equivalent forms
-- statement:
--   For all $k,\ell,c,\alpha,\beta$, with $C_0=\mathrm{rowspace}(F)^\perp$: if $u,u'\in S_0$ and $u\neq u'$, then i) $u-u'\notin C_0$ or ii) $u-u'\in\mathrm{iso}(C_0^\perp)$; moreover, for every $w$, $w\notin C_0\iff F\odot w^T\neq0^T$, and $\mathrm{iso}(C_0^\perp)=\mathrm{rowspace}(F_I)$, so i) and ii) are equivalent to $F\odot(u-u')^T\neq0^T$ and $u-u'\in\mathrm{rowspace}(F_I)$.
--
--   Differences from the source:
--   - reading: "the code E_0" → the canonical code (U_0, D_0) of Prop. 2.2, S_0 = S_0(α, β) for every α, β; reason: E_0 is not otherwise defined; S_0 depends on α, β
--   - generalization: "(equivalently: F ⊙ (u − u′)^T ≠ 0^T)" for differences of elements of S_0 → w ∉ C_0 ↔ syndrome F w ≠ 0 for every w, and iso(C_0^⊥) = rowspace(F_I); reason: the equivalences hold for all vectors; they specialize to w = u − u′
--   - encoding: iso(C_0^⊥) → iso (perp C_0) = C_0^⊥ ∩ (C_0^⊥)^⊥; reason: definition of iso as the radical (Remark, p. 6)
--   - encoding: Alice's n = k + ℓ + c qubits (message, ancilla |0⟩^{⊗ℓ}, ebit halves) and Bob's c qubits → Alice's qubits labelled Fin k ⊕ Fin ℓ ⊕ Fin c in this order, Bob's Fin c, ebit j pairs Alice's ebit half j with Bob's qubit j; reason: Lean convention for the register layout of p. 12; same code
-- source:
--   arXiv:quant-ph/0608027v2, Proposition 2.3, p. 14

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Proposition 2.3 (p. 14).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Proposition 2.3** (p. 14). With `C_0 = rowspace(F)^⊥`: for all `α, β`, distinct `u, u' ∈ S_0` satisfy
i) `u - u' ∉ C_0` or ii) `u - u' ∈ iso(C_0^⊥)`; and these conditions are equivalent to
`F ⊙ (u - u')^T ≠ 0` and `u - u' ∈ rowspace(F_I)` respectively. -/
theorem proposition_2_3 (k ℓ c : ℕ)
    (α β : (Fin ℓ → ZMod 2) × (Fin c → ZMod 2) × (Fin c → ZMod 2) → (Fin k → ZMod 2)) :
    (∀ u ∈ S0 α β, ∀ u' ∈ S0 α β, u ≠ u' →
      u - u' ∉ perp (Submodule.span (ZMod 2) (Set.range (canonF k ℓ c))) ∨
      u - u' ∈ iso (perp (perp (Submodule.span (ZMod 2) (Set.range (canonF k ℓ c)))))) ∧
    (∀ w : SympVec (CanonReg k ℓ c),
      w ∉ perp (Submodule.span (ZMod 2) (Set.range (canonF k ℓ c))) ↔ syndrome (canonF k ℓ c) w ≠ 0) ∧
    iso (perp (perp (Submodule.span (ZMod 2) (Set.range (canonF k ℓ c))))) =
      Submodule.span (ZMod 2) (Set.range (fun i : Fin ℓ => canonF k ℓ c (Sum.inl i))) := by sorry

end CatalyticQEC
