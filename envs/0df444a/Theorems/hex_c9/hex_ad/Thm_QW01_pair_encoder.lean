-- Prove2me | Theorems.hex_c9.hex_ad.Thm_QW01_pair_encoder
-- name    : QW01.pair_encoder
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-17T23:00:51.785151+00:00
-- url     : https://prove2.me/theorems/c9ad4970-ba86-5426-bfa5-24eee6977c25
-- title:
--   A phase-independent full-rate encoder for each pair
-- statement:
--   Fix a prime $p\ge5$ and two distinct histories $i,j\in\{0,1,2\}$. Let $\mathcal U_h$ denote all admissible lifts of history $h$ and $N_U$ the resulting three-site channel. For trace-preserving finite Kraus encoders $E$ from one logical site to three physical sites and decoders $R$ in the opposite direction, prove
--   $$
--   \exists E\quad \forall h\in\{i,j\}\quad\forall U\in\mathcal U_h\quad\exists R\qquad R\circ N_U\circ E=\mathrm{id}_{M_p(\mathbb C)}.
--   $$
--   The encoder can depend on the chosen pair. Only the decoder needs to know which implementation ran.
-- source:
--   One encoder for any pair, none for the triple. Private research note prepared for Matthew Protti, 17 December 2026, p. 3, §§4–6. AI-assisted derivation.

import Definitions.hex_fc.hex_09.Def_QW01_recovers

namespace QW01

theorem pair_encoder (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (i j : Fin 3) (hne : i ≠ j) :
    ∃ (m : ℕ) (E : Encoder p m), tp E ∧
      ∀ h : Fin 3, (h = i ∨ h = j) → ∀ U : Gates p, valid h U → recovers E U := by sorry

end QW01
