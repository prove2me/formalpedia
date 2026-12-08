-- Prove2me | Theorems.hex_5b.hex_3b.Thm_CatalyticQEC_distance_corrects_t
-- name    : CatalyticQEC.distance_corrects_t
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:22.794502+00:00
-- url     : https://prove2.me/theorems/5b3bc0fc-dc3f-5ca8-8c8d-131367629d96
-- title:
--   Distance 2t+1 corrects t errors (Sec. 2.4, p. 17) — the Theorem 2.4 code of a distance-(2t+1) code corrects all errors of weight ≤ t
-- statement:
--   Let $C\le(\mathbb Z_2)^{2n}$ have distance at least $2t+1$. Then (i) distinct $u,u'$ of weight $\le t$ satisfy $u-u'\notin C$ or $u-u'\in\mathrm{iso}(C^\perp)$; (ii) for every Theorem 2.4 basis $(u_i,v_i)$ of $C$ (with its $k,\ell,c$) there is an isometric encoder $U_{\mathrm{enc}}$ whose codespace is the joint eigenspace of $G$ for eigenvalues $\pm1$ and a CPTP decoder $D$ with $D\circ(\hat N_w\otimes\mathrm{id}_B)\circ(\hat U_{\mathrm{enc}}\otimes\mathrm{id}_B)\circ\hat U_{\mathrm{app}}=\mathrm{id}^{\otimes k}$ for every $w$ with $\mathrm{wt}(w)\le t$.
--
--   Differences from the source:
--   - generalization: a code with distance d = 2t + 1 → HasDistance C (2t + 1): distance at least 2t + 1; reason: covers codes of exact distance 2t + 1
--   - reading: "can correct t errors" → corrects the error set {u : wt(u) ≤ t} (the second half of the definition, "but not {u : wt(u) ≤ t + 1}", is not claimed); reason: the sentence compares the distance with Theorem 2.4's correction condition only
--   - reading: "a code" corrects → the [[n, k; c]] code of Theorem 2.4 built from C (for every admissible H), encoder independent of the error set; reason: the sentence refers to Theorem 2.4's construction
-- source:
--   arXiv:quant-ph/0608027v2, Distance 2t+1 corrects t errors (Sec. 2.4, p. 17), p. 17

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels
import Definitions.hex_2a.hex_6f.Def_CatalyticQEC_Codes

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 2.4, distance 2t+1 (p. 17).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Distance `2t + 1` corrects `t` errors** (Sec. 2.4, p. 17). If the symplectic code `C` has distance at
least `2t + 1`, the error set `{u : wt(u) ≤ t}` satisfies the condition of Theorem 2.4, and for every
Theorem 2.4 basis of `C^⊥` there is an `[[n, k; c]]` EAQEC encoder whose codespace is the joint eigenspace
of `G` and a decoder correcting every error of weight `≤ t`. -/
theorem distance_corrects_t {n : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n))) (t : ℕ)
    (hd : HasDistance C (2 * t + 1)) :
    (∀ u u' : SympVec (Fin n), wt u ≤ t → wt u' ≤ t → u ≠ u' →
      u - u' ∉ C ∨ u - u' ∈ iso (perp C)) ∧
    ∀ {k ℓ c : ℕ} (u v : CanonReg k ℓ c → SympVec (Fin n)), IsParityCheckBasis C u v →
      ∃ Uenc : Matrix (Bits (Fin n)) (Bits (Fin k) × Bits (Fin c)) ℂ, IsIsometry Uenc ∧
        (∃ lam : RowIdx ℓ c → ℂ, (∀ r, lam r = 1 ∨ lam r = -1) ∧
          (codespace (eaEncIso Uenc) : Set (Bits (Fin n) × Bits (Fin c) → ℂ)) =
            {ψ | ∀ r, augOp (hRows u v) r *ᵥ ψ = lam r • ψ}) ∧
        ∃ D : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)), IsCPTP D ∧
          ∀ w : SympVec (Fin n), wt w ≤ t → CorrectsPauliError (eaEncIso Uenc) D w := by sorry

end CatalyticQEC
