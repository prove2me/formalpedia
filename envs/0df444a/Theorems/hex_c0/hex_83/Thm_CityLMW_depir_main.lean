-- Prove2me | Theorems.hex_c0.hex_83.Thm_CityLMW_depir_main
-- name    : CityLMW.depir_main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.870464+00:00
-- url     : https://prove2.me/theorems/c08362b9-bb39-5c32-af2c-9de0d714000b
-- title:
--   Theorem 4.4 — DEPIR from ASHE and polynomial preprocessing
-- statement:
--   Let $d$ be prime, $N\le d^m$, $E$ an ASHE correct for at most $T\ge d^m$ terms and total degree $<D$ with $m(d-1)<D$, and $PP$ a correct preprocessing scheme for individual degree $<d$ whose evaluator reads at most $t$ cells. Then $\mathrm{depirOfASHE}(d,m,N,E,PP)$ (1) is perfectly correct; (2) answers a query $\mathrm{ct}$ from its table of $S$ cells reading only the cells $\mathsf{probes}(\mathrm{ct})$, at most $t$ of them; and (3) for every $k$ and every adaptive $k$-query adversary $A$, $$\mathrm{Adv}^{k\text{-query}}(A)=k\cdot\mathrm{Adv}^{\mathrm{cpa},m}_E\bigl(\mathsf{depirRed}(\mathsf{hybRed}(A))\bigr).$$
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Algorithm 4.3 and Theorem 4.4, pp. 21–23 (Theorem 2.1 is taken as the PolyPrep interface)

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Theorem 4.4 (DEPIR from ASHE and preprocessing), concrete form.** Let `d` be prime,
`N ≤ d^m`, `E` an ASHE scheme correct for at most `T ≥ d^m` terms and total degree
`< D` with `m(d-1) < D`, and `PP` a correct preprocessing scheme for individual degree `< d`
whose evaluator reads at most `t` cells. Then `depirOfASHE d m N E PP`
1. is perfectly correct;
2. answers a query `ct` from its table of `PP.S` cells by reading only the cells
   `PP.probes ct`, at most `t` of them, which `ct` alone determines (two tables that agree on
   those cells give the same answer); and
3. for every `k` and every adaptive `k`-query adversary `A`, has `k`-query advantage equal to
   `k` times the `m`-message IND-CPA advantage of the fixed reduction
   `depirRed (hybRed A)` against `E`. -/
theorem depir_main (d m N : ℕ) [Fact d.Prime] (E : ASHE d) (PP : PolyPrep E.R m)
    (D T t : ℕ) (hN : N ≤ d ^ m) (hD : m * (d - 1) < D) (hT : d ^ m ≤ T)
    (hE : E.Correct D T) (hPP : PP.Correct d) (ht : ∀ x, (PP.probes x).length ≤ t) :
    (depirOfASHE d m N E PP).Correct ∧
    (∀ (ct : Fin m → E.R) (tab tab' : Fin PP.S → PP.Cell),
        (∀ a ∈ PP.probes ct, tab a = tab' a) →
          (depirOfASHE d m N E PP).resp tab ct = (depirOfASHE d m N E PP).resp tab' ct) ∧
    (∀ ct : Fin m → E.R, (PP.probes ct).length ≤ t) ∧
    ∀ (k : ℕ) (A : MAdv N (depirOfASHE d m N E PP).Ct),
      advMulti (depirOfASHE d m N E PP) k A =
        k * advCPA E m (depirRed d m N E (hybRed (depirOfASHE d m N E PP) k A)) := by sorry

end CityLMW
