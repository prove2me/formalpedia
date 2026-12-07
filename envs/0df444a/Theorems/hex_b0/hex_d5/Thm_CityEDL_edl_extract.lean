-- Prove2me | Theorems.hex_b0.hex_d5.Thm_CityEDL_edl_extract
-- name    : CityEDL.edl_extract
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:33.420969+00:00
-- url     : https://prove2.me/theorems/b0d5c981-69e3-50f1-a1e3-e77881d5c04d
-- title:
--   Extraction in the EDL simulation
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$. For every forger with query bounds $q_1,q_2,q_S$ and every $a,b\in\mathbb Z_p$, $$\Pr[\text{simulated forgery on }(g^a,g^b)\text{ is valid}]\le\Pr[\mathrm{edlRed}(g^a,g^b)=g^{ab}]+\frac{q_2+1}{|C|}.$$
-- source:
--   https://cryptology.city

import Definitions.hex_94.hex_83.Def_CityEDL

open scoped ENNReal
open CryptologyCity CityKW

namespace CityEDL


/-- **Extraction in the EDL simulation.** For every CDH instance `(g^a, g^b)`, the simulated
forgery is valid with probability at most the probability that `edlRed` outputs `g^{ab}` plus
`(q₂ + 1)/|C|`. -/
theorem edl_extract {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M] {R : Type*}
    [DecidableEq R] [Fintype R] [Nonempty R] (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (q₁ q₂ qS : ℕ) (F : EDLForger G M R p)
    (hF : ∀ X, ∀ P ∈ (F X).support, P.Within q₁ q₂ qS) (a b : ZMod p) :
    edlSimGame g p C hC F (g ^ a.val) (g ^ b.val) true ≤
      edlRed g p C hC F (g ^ a.val) (g ^ b.val) (g ^ (a * b).val) +
        ((q₂ + 1 : ℕ) : ℝ≥0∞) / C.card := by sorry

end CityEDL
