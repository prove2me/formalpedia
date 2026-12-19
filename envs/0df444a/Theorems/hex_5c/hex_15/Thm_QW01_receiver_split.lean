-- Prove2me | Theorems.hex_5c.hex_15.Thm_QW01_receiver_split
-- name    : QW01.receiver_split
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-17T23:00:25.66422+00:00
-- url     : https://prove2.me/theorems/5c15abdc-c741-56b9-b9eb-1f861f5128eb
-- title:
--   Exact pullback on the receiver Weyl basis
-- statement:
--   Let $p\ge5$ be prime, $i\in\{0,1,2\}$ and $U$ any admissible lift of history $i$. Let $N_U^*$ denote the channel adjoint and $D$ the three-site Weyl word. Write $B_i(v)$ and $V_i(v)$ for the labels defined by `received` and `senderPlane`, respectively. There is one character $c$ of the additive group $\mathbb F_p^2$ with $c(0)=1$ and $|c(v)|=1$ such that
--   $$
--   N_U^*(D(B_i(v)))=c(v)D(V_i(v))\quad\text{for all }v\in\mathbb F_p^2.
--   $$
--   For every three-site label $y$ outside the image of $B_i$, prove $N_U^*(D(y))=0$. These two cases account for the entire receiver basis.
-- source:
--   One encoder for any pair, none for the triple. Private research note prepared for Matthew Protti, 17 December 2026, p. 2, §§1–3. AI-assisted derivation.

import Definitions.hex_fc.hex_09.Def_QW01_recovers

namespace QW01

theorem receiver_split (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (i : Fin 3)
    (U : Gates p) (hu : valid i U) :
    (∃ c : Word p → ℂ, c 0 = 1 ∧ (∀ u v, c (u+v) = c u * c v) ∧
      ∀ v, star (c v) * c v = 1 ∧
        pull U (word3 (received i v)) = c v • word3 (senderPlane i v)) ∧
    (∀ y : Labels p, (¬ ∃ v, y = received i v) → pull U (word3 y) = 0) := by sorry

end QW01
