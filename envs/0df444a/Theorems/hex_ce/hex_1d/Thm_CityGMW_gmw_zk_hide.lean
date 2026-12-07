-- Prove2me | Theorems.hex_ce.hex_1d.Thm_CityGMW_gmw_zk_hide
-- name    : CityGMW.gmw_zk_hide
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:02.306353+00:00
-- url     : https://prove2.me/theorems/ce1d9fb9-ba3a-5996-a9f6-1b4b36978fa9
-- title:
--   GMW 3-colouring: computational zero knowledge from commitment hiding
-- statement:
--   Under the hypotheses of `gmw_zk`, with $n=|V|$ and $m=|E|$:
--   $$\mathrm{advZK}(D) \le 2\left(1-\tfrac1m\right)^t + \left(\tfrac{t(t-1)}{2m}+t\right) n\,\delta_1 + t\,n\,\delta_D,$$
--   where $\delta_1$ and $\delta_D$ are the single-commitment hiding advantages of `hybRed (zkRed φ V* Distinguisher.one)` and `hybRed (zkRed φ V* D)`. So for every malicious verifier, the real one-round view of GMW is indistinguishable from the simulator's output up to the simulation error $2(1-1/m)^t$ and a polynomial multiple of the hiding advantage of explicit reductions.
-- source:
--   Goldreich, Micali, Wigderson, Proofs that yield nothing but their validity or all languages in NP have zero-knowledge proof systems, J. ACM 38(3), 1991, https://doi.org/10.1145/116825.116852, Section 4 (graph 3-colourability protocol)

import Definitions.hex_eb.hex_cd.Def_CityGMW

namespace CityGMW

/-- **GMW zero knowledge from single-commitment hiding.** Under the hypotheses of `gmw_zk`,
with `n = |V|`, `m = |E|`:
`advZK ≤ 2 (1 - 1/m)^t + (t (t-1) / (2m) + t) · n · δ₁ + t · n · δ_D`,
where `δ₁`, `δ_D` are the hiding advantages of `hybRed (zkRed φ V* 1)` and
`hybRed (zkRed φ V* D)`. -/
theorem gmw_zk_hide {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) [Nonempty (Edge E)]
    (Vf : Verifier Cm V E) (D : Distinguisher (Option (View Cm Vf))) (t : ℕ) :
    advZK Cm φ Vf t D ≤
      2 * (1 - 1 / (E.card : ℝ)) ^ t +
      ((t : ℝ) * (t - 1) / (2 * E.card) + t) * Fintype.card V *
        advHide Cm (hybRed Cm (zkRed Cm φ Vf (Distinguisher.one _))) +
      (t : ℝ) * Fintype.card V * advHide Cm (hybRed Cm (zkRed Cm φ Vf D)) := by
  sorry

end CityGMW
