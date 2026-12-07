-- Prove2me | Theorems.hex_72.hex_21.Thm_CityLMW_depir_secure
-- name    : CityLMW.depir_secure
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:37.34263+00:00
-- url     : https://prove2.me/theorems/722176ec-eb48-5eaa-af28-c9fb30dcd26e
-- title:
--   Security of DEPIR from ASHE
-- statement:
--   For every ASHE scheme $E$, preprocessing scheme $PP$ and one-query adversary $A$, $\mathrm{Adv}^{\mathrm{depir}}_{\mathrm{depirOfASHE}}(A)=\mathrm{Adv}^{\mathrm{cpa},m}_E(\mathsf{depirRed}(A))$, where $\mathsf{depirRed}(A)$ challenges on the base-$d$ digit vectors of $i_0,i_1$.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Security paragraph after Algorithm 4.3, p. 22

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Security of Algorithm 4.3.** For every ASHE scheme `E`, preprocessing scheme `PP` and
one-query adversary `A`, the DEPIR advantage of `A` equals the `m`-message IND-CPA advantage
of the fixed reduction `depirRed A` against `E`. -/
theorem depir_secure (d m N : ℕ) [NeZero d] (E : ASHE d) (PP : PolyPrep E.R m)
    (A : DAdv N (depirOfASHE d m N E PP).Ct) :
    advDEPIR (depirOfASHE d m N E PP) A = advCPA E m (depirRed d m N E A) := by sorry

end CityLMW
