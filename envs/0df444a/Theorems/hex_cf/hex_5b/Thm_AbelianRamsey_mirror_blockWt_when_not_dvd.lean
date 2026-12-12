-- Prove2me | Theorems.hex_cf.hex_5b.Thm_AbelianRamsey_mirror_blockWt_when_not_dvd
-- name    : AbelianRamsey.mirror_blockWt_when_not_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:37.701222+00:00
-- url     : https://prove2.me/theorems/cf5b7d08-6ce2-5fa8-84e2-f8f27472c6bd
-- title:
--   Mirror block Wt when not dvd: Key single-point perturbation identity: when `h ∤ m`, every `m`-block of `mirrorS h p`
-- statement:
--   Key single-point perturbation identity: when `h ∤ m`, every `m`-block of `mirrorS h p`
--       still lies in `{⌊m*p/h⌋, ⌊m*p/h⌋ + 1}`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.mirror_blockWt_when_not_dvd` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L786-L881

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.mirror_blockWt_when_not_dvd (h p i m : Nat) (hh : 2 ≤ h) (hp1 : 1 ≤ p)
    (hgcd : Nat.gcd p h = 1) (hndvd : m % h ≠ 0) :
    (m * p) / h ≤ blockWt (mirrorS h p) i m ∧
    blockWt (mirrorS h p) i m ≤ (m * p) / h + 1 := by sorry
