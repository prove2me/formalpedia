-- Prove2me | Theorems.hex_50.hex_6b.Thm_CityYao_twopc_secure
-- name    : CityYao.twopc_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:15.096513+00:00
-- url     : https://prove2.me/theorems/506b6bc4-2d22-505a-9f84-feefb8cc6510
-- title:
--   Semi-honest security of Yao's two-party protocol (OT-hybrid)
-- statement:
--   Let $y=C(x_1\Vert x_2)$ for a well-formed circuit $C$. (1) For every distinguisher, party 1's view (input, coins, received output) is distributed exactly as $\mathrm{sim}_1(x_1,y)$. (2) For every distinguisher $D$ of party 2's views (input, garbled tables, party 1's labels, decoding information, OT outputs), the distinguishing advantage between the real view and $\mathrm{sim}_2(x_2,y)$ is at most $\sum_{i}\mathrm{Adv}^{\mathrm{prf}}_F(\mathrm{privRed}_{F,C,x_1\Vert x_2,\mathrm{viewRed}(D),i})$. With perfect correctness this is semi-honest security for the deterministic functionality $C$.
-- source:
--   Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175, Theorem 4

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Semi-honest security of Yao's two-party protocol** (OT-hybrid model). Let
`y = C(x₁ ‖ x₂)`. (1) Party 1's view is distributed *exactly* as `sim₁ x₁ y` on fresh coins.
(2) For every distinguisher `D` of party 2's views, its advantage between the real view and
`sim₂ F C x₂ y` is at most the sum over wires of the PRF advantages of the fixed reductions
`privRed F C (x₁ ‖ x₂) (viewRed x₂ D) i`. Together with `twopc_correct` (both outputs equal
`y` with certainty) this is semi-honest security for the deterministic functionality `C`. -/
theorem twopc_secure {n₁ n₂ G m κ : ℕ} (F : Key κ → Tw G → Lab κ)
    (C : Circuit (n₁ + n₂) G m) (hC : C.WF) (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool) :
    (∀ D : Dist (View1 n₁ n₂ G m κ),
      prob (fun q : D.Ω × Coins (n₁ + n₂) G κ => D.run q.1 (view₁ F C x₁ x₂ q.2) = true) =
        prob (fun q : D.Ω × Coins (n₁ + n₂) G κ =>
          D.run q.1 (sim₁ x₁ (eval C (Fin.append x₁ x₂)) q.2) = true)) ∧
    (∀ D : Dist (View2 n₁ n₂ G m κ),
      |prob (fun q : D.Ω × Coins (n₁ + n₂) G κ => D.run q.1 (view₂ F C x₁ x₂ q.2) = true) -
        prob (fun q : D.Ω × SimCoins (n₁ + n₂) G κ =>
          D.run q.1 (sim₂ F C x₂ (eval C (Fin.append x₁ x₂)) q.2) = true)| ≤
        ∑ i : Fin (n₁ + n₂ + G), advPRF F (privRed F C (Fin.append x₁ x₂) (viewRed x₂ D) i)) := by
  sorry

end CityYao
