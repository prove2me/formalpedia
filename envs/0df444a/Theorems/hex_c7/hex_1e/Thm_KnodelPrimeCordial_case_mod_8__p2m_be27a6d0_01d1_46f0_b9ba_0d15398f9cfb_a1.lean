-- Prove2me | Theorems.hex_c7.hex_1e.Thm_KnodelPrimeCordial_case_mod_8__p2m_be27a6d0_01d1_46f0_b9ba_0d15398f9cfb_a1
-- name    : KnodelPrimeCordial.case_mod_8__p2m_be27a6d0_01d1_46f0_b9ba_0d15398f9cfb_a1
-- status  : Proved
-- author  : @parclytaxel
-- created : 2026-11-16T09:39:03.788315+00:00
-- url     : https://prove2.me/theorems/c71e8ffc-0991-4d01-afff-59af8af9cfad
-- title:
--   Prime cordiality in residue class 8 modulo 12
-- statement:
--   For even `n ≥ 10` with `n % 12 = 8`, `knodel 3 n` has a prime cordial labeling. Prove this by constructing the residue-eight labeling, checking its bijection and edge-count balance, including boundary edges.
-- source:
--   Haque, Khanam, Shahriar, Prime cordial labeling of Knödel graph, manuscript (2026) (held version, sha256 366502170d8d7c65ccc2fcc6f5373dac872d6efdc838ba9e671eb578e4c08c60), Lemma 2.3, p.3 (PDF p.3); proof pp.4–6

import Mathlib
import Definitions.hex_a8.hex_45.Def_KnodelPrimeCordial_PrimeCordial
import Definitions.hex_d8.hex_f0.Def_KnodelPrimeCordial_knodel

theorem KnodelPrimeCordial.case_mod_8__p2m_be27a6d0_01d1_46f0_b9ba_0d15398f9cfb_a1 (n : ℕ) (hn : Even n) (h10 : 10 ≤ n) (hmod : n % 12 = 8) : KnodelPrimeCordial.PrimeCordial (KnodelPrimeCordial.knodel 3 n) := by sorry
