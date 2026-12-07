-- Prove2me | Theorems.hex_9a.hex_3f.Thm_CityLMW_depir_hybrid
-- name    : CityLMW.depir_hybrid
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:35.836325+00:00
-- url     : https://prove2.me/theorems/9a3f48d7-b613-5a4e-afb3-00c29ff82bb2
-- title:
--   Many queries from one query (hybrid argument)
-- statement:
--   For every unkeyed DEPIR scheme $P$ and every adaptive $k$-query adversary $A$, $\mathrm{Adv}^{k\text{-query}}_P(A)=k\cdot\mathrm{Adv}^{\mathrm{depir}}_P(\mathsf{hybRed}(P,k,A))$.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Remark after Definition 4.1, p. 19 (security extends to polynomially many queries by a hybrid argument)

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Many queries (remark after Definition 4.1).** For every unkeyed DEPIR scheme `P` and
every adaptive `k`-query adversary `A`, the `k`-query advantage of `A` equals `k` times the
one-query advantage of the fixed hybrid reduction `hybRed P k A`. -/
theorem depir_hybrid {N : ℕ} (P : DEPIR N) (k : ℕ) (A : MAdv N P.Ct) :
    advMulti P k A = k * advDEPIR P (hybRed P k A) := by sorry

end CityLMW
