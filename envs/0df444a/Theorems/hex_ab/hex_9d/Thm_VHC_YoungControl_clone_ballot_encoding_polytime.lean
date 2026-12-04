-- Prove2me | Theorems.hex_ab.hex_9d.Thm_VHC_YoungControl_clone_ballot_encoding_polytime
-- name    : VHC.YoungControl.clone_ballot_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T00:00:48.173782+00:00
-- url     : https://prove2.me/theorems/ab9d6ad1-0544-5dd2-ab49-f18c24fa7d6f
-- title:
--   Polynomial-time encoding of a complete cyclically cloned ballot
-- statement:
--   For an encoded serial $s$, residual width $d$, and logical ballot $L$, a deterministic polynomial-time Cook transducer outputs the concatenated cyclic clone blocks of width $s+d$ and rotation $s$ in ballot order. The transducer returns the empty word on malformed triple encodings.
-- source:
--   Implementation lemma for VHC.YoungControl.graphElection and its cloneBlock definition in the Young voter-control reduction, Fitzsimmons et al., Very Hard Electoral Control Problems, Theorems 9–10, https://arxiv.org/abs/1811.05438.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open CookPvsNP VHC

namespace VHC.YoungControl
theorem clone_ballot_encoding_polytime :
    ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ x : ℕ × ℕ × List ℕ, f (Code.code x) =
        Code.code (x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1))) ∧
      ∀ w, (¬ ∃ x : ℕ × ℕ × List ℕ, w = Code.code x) → f w = [] := by sorry
end VHC.YoungControl
