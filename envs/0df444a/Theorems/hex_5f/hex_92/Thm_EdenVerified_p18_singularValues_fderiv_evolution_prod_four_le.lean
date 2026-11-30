-- Prove2me | Theorems.hex_5f.hex_92.Thm_EdenVerified_p18_singularValues_fderiv_evolution_prod_four_le
-- name    : EdenVerified.p18_singularValues_fderiv_evolution_prod_four_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:48:11.398319+00:00
-- url     : https://prove2.me/theorems/5f92f123-116b-41df-91a5-f499753c3a8d
-- title:
--   Eden Verified: p18 singular Values fderiv evolution prod four le
-- statement:
--   The Eden Verified construction uses the p18 singular Values fderiv evolution prod four le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Solution.lean#L1565-L1570
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Solution.lean#L1565-L1570

import Definitions.hex_dc.hex_d6.Def_Eden
import Definitions.hex_09.hex_8a.Def_Eden_Solution
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
open Eden
open EdenVerified

theorem EdenVerified.p18_singularValues_fderiv_evolution_prod_four_le :
    ∀ {c t : ℝ}
    (hc : 4 ≤ c) (ht : 0 ≤ t) {p : PhaseSpace} (hp : p ∈ attractor),
    (∏ i : Fin 4, (fderiv ℝ (evolution c t) p).toLinearMap.singularValues i) ≤
      Real.exp (4 * t) := by sorry
