-- Prove2me | Theorems.hex_6e.hex_2e.Thm_KnodelPrimeCordial_pair_index_mod_6_surjective__p2m_ae6d8231_810e_48e1_8a23_71cafce1ec8b_a1
-- name    : KnodelPrimeCordial.pair_index_mod_6_surjective__p2m_ae6d8231_810e_48e1_8a23_71cafce1ec8b_a1
-- status  : Proved
-- author  : @parclytaxel
-- created : 2026-11-16T10:37:16.802554+00:00
-- url     : https://prove2.me/theorems/6e2ef834-35e8-4bfb-a6aa-a62111b7ac58
-- title:
--   The pair indexing reaches every index
-- statement:
--   Under the target hypotheses, every index from zero through `n - 1` is the value of the pair-index function.
-- source:
--   Haque, Khanam, Shahriar, Prime cordial labeling of Knödel graph, manuscript (2026) (held version, sha256 366502170d8d7c65ccc2fcc6f5373dac872d6efdc838ba9e671eb578e4c08c60), Lemma 2.3, p.3 (PDF p.3); proof pp.4–6

import Mathlib

theorem KnodelPrimeCordial.pair_index_mod_6_surjective__p2m_ae6d8231_810e_48e1_8a23_71cafce1ec8b_a1 (n : ℕ) (hn : Even n) (h10 : 10 ≤ n) (hmod : n % 12 = 6) :
    Set.SurjOn
      (fun v : Fin 2 × Fin (n / 2) =>
        if v.1 = 0 then (2 * v.2.val) % n else (2 * v.2.val + n - 1) % n)
      Set.univ (Set.Icc 0 (n - 1)) := by sorry
