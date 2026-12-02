-- Prove2me | Theorems.hex_ad.hex_0f.Thm_AnholcerEtAl2026_chrono_floor
-- name    : AnholcerEtAl2026.chrono_floor
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T13:24:57.718099+00:00
-- url     : https://prove2.me/theorems/ad0f5a22-3a3d-591b-b8c8-63f856f7fc9f
-- title:
--   Lemma 2.3: chronological floor
-- statement:
--   In every profile, the item taken at turn $p$ (from $0$) is worth at least $c(p)=m-p$ to its picker, and hence $F_i\le v_i(X_i)$ for every agent $i$.
-- source:
--   M. Anholcer, M. Bartkowiak, B. Bosek, J. Grytczuk, How long can a draft be fair? Picking orders that guarantee EFX for every Borda profile, arXiv:2611.41596v1 (2026), Lemma 2.3

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib

namespace AnholcerEtAl2026
open Finset

theorem chrono_floor {n : ℕ} (w : List (Fin n)) (σ : Fin n → Equiv.Perm (Fin w.length)) :
    (∀ p, cval w p ≤ val σ (w.get p) (taken σ (turnFn w) p)) ∧
      ∀ i, F w i ≤ worth σ i (bundle σ (turnFn w) i) := by sorry

end AnholcerEtAl2026
