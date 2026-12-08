-- Prove2me | Theorems.hex_a8.hex_91.Thm_CatalyticQEC_cqec_of_eaqec
-- name    : CatalyticQEC.cqec_of_eaqec
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:00.275137+00:00
-- url     : https://prove2.me/theorems/a8911a7a-6ca2-58e1-a221-7f2eb2edff7e
-- title:
--   EAQEC code gives CQEC code (Sec. 4, p. 19) (corrected: CQEC encoder type k → n + c qubits) — every [[n, k; c]] EAQEC code yields an [[n, k; c]] CQEC code
-- statement:
--   Let $N$ be a CPTP map on $n$ qubits and $(\hat U_{\mathrm{enc}},D)$ an $[[n,k;c]]$ EAQEC code for $N$: $U_{\mathrm{enc}}$ an isometry from $k$ message qubits and Alice's $c$ ebit halves into $n$ qubits, $D$ CPTP from $n+c$ qubits to $k$ qubits, $D\circ(N\otimes\mathrm{id}_B)\circ(\hat U_{\mathrm{enc}}\otimes\mathrm{id}_B)\circ\hat U_{\mathrm{app}}=\mathrm{id}^{\otimes k}$. Then there is an $[[n,k;c]]$ CQEC code $(E,D')$ for $N$: an isometry $E$ from $k$ qubits into $n$ channel qubits and $c$ catalyst qubits and a CPTP $D'$ with $D'\circ(N\otimes\mathrm{id}^{\otimes c})\circ\hat E=\mathrm{id}^{\otimes k}$.
--
--   Differences from the source:
--   - correction: CQEC encoder E : L^{⊗k} ⊗ L^{⊗c} → L^{⊗n} (p. 19) → E : k qubits → n channel qubits ⊗ c catalyst qubits (IsCQECCode); reason: typo copied from the EAQEC definition: (39) composes E with N ⊗ id^{⊗c} on n + c qubits and returns k qubits, and Figure 5 feeds k − c data and c catalyst qubits in and n + c out
--   - reading: "with the same parameters" → the same (n, k, c) and the same channel N; reason: parameters of an [[n, k; c]] code
--   - encoding: CPTP maps and identities of superoperators D ∘ N ∘ Û = id → CPTP = finite Kraus representation with Σ K†K = 1; superoperators as functions on all matrices, identities as function equalities; reason: every CPTP map on finite-dimensional spaces has a finite Kraus representation; maps are linear, so equality on all matrices is equality on states
-- source:
--   arXiv:quant-ph/0608027v2, EAQEC code gives CQEC code (Sec. 4, p. 19), p. 19

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
import Definitions.hex_52.hex_e7.Def_CatalyticQEC_Channels

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 4, EAQEC code gives CQEC code (p. 19).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **EAQEC code gives CQEC code** (Sec. 4, p. 19, Figure 5). Every `[[n, k; c]]` EAQEC code `(Û_enc, D)` for a
channel `N` (`D ∘ (N ⊗ id_B) ∘ (Û_enc ⊗ id_B) ∘ Û_app = id^{⊗k}`) gives an `[[n, k; c]]` CQEC code for `N`:
an isometry `E` from `k` qubits into `n` channel qubits and `c` catalyst qubits and a CPTP `D'` with
`D' ∘ (N ⊗ id^{⊗c}) ∘ Ê = id^{⊗k}`. -/
theorem cqec_of_eaqec {n k c : ℕ} (N : Superop (Bits (Fin n)) (Bits (Fin n))) (hN : IsCPTP N)
    (Uenc : Matrix (Bits (Fin n)) (Bits (Fin k) × Bits (Fin c)) ℂ) (hU : IsIsometry Uenc)
    (D : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k))) (hD : IsCPTP D)
    (hcode : ∀ ρ, D (tensorId (Bits (Fin c)) N (conjMap (eaEncIso Uenc) ρ)) = ρ) :
    ∃ (E : Matrix (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k)) ℂ)
      (D' : Superop (Bits (Fin n) × Bits (Fin c)) (Bits (Fin k))), IsCQECCode N E D' := by sorry

end CatalyticQEC
