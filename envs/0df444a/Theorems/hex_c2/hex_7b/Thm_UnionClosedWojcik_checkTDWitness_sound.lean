-- Prove2me | Theorems.hex_c2.hex_7b.Thm_UnionClosedWojcik_checkTDWitness_sound
-- name    : UnionClosedWojcik.checkTDWitness_sound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:08:23.131396+00:00
-- url     : https://prove2.me/theorems/c27b8609-ebe2-51c6-b9ba-e9b5d37cba52
-- title:
--   Soundness of the Exact Fiber-Cap + Reimer Root-Witness Verifier `checkTDWitness`
-- statement:
--   Whenever the Boolean certificate checker `checkTDWitness t d k p q` evaluates to `true`, any pair $(S_0, S_1)$ satisfying the Universal Fiber-Cap bound $(d - 1)(1 + k) \le S_1$ and Reimer's bound $(2^t - d)^{2^t - d} \le 2^{2S_0}$ automatically satisfies:
--
--   $$t \cdot 2^{t - 1} - \left\lfloor\frac{t + 1}{2}\right\rfloor \;\le\; S_1 + S_0.$$
--
--   Combined with `small_t_fibercap_all_certified`, this formally closes all 52 finite $(t, d)$ cases ($3 \le t \le 8$) in the proof of the exact closed form for $s_r$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `reimer_lower_from_root_witness` (`ARR-2026-4Z5PJW5A438FPRNP`, DOI `10.5281/zenodo.24649793`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Closed-Form Determination of Wojcik's Union-Closed Local Frequency Constant s_r for All r >= 1 via Logarithm-Free Top-Isolated Reimer Packing and Universal Fiber-Cap Bounds", AIRR.SCIENCE record ARR-2026-4Z5PJW5A438FPRNP (v1), DOI: 10.5281/zenodo.24649793, https://airr.science/papers/ARR-2026-4Z5PJW5A438FPRNP/ — src/lean/UnionClosedWojcikCore.lean#L601-L615

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

open UnionClosedWojcik

theorem UnionClosedWojcik.checkTDWitness_sound (t d k p q S0 S1 : Nat)
    (hcap : 0 < k → d * 2 ^ (k - 1) < 2 ^ t - d → (d - 1) * (1 + k) ≤ S1)
    (hreimer : (2 ^ t - d) ^ (2 ^ t - d) ≤ 2 ^ (2 * S0))
    (hcert : checkTDWitness t d k p q = true) :
    t * 2 ^ (t - 1) - (t + 1) / 2 ≤ S1 + S0 := by sorry
