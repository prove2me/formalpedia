-- Prove2me | Theorems.hex_bc.hex_15.Thm_VHC_YoungControl_clone_profile_encoding_polytime
-- name    : VHC.YoungControl.clone_profile_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T00:28:29.295466+00:00
-- url     : https://prove2.me/theorems/bc15b0a0-7fe1-5089-b09c-cf6efc03aea0
-- title:
--   Polynomial-time encoding of an entire serial-tagged cloned voter profile
-- statement:
--   A deterministic polynomial-time Cook machine transforms an entire encoded list of ballot descriptors into the corresponding physical profile. Each descriptor gives its own serial, residual clone width, and ordered logical ranking. The transducer preserves ballot order and maps malformed encodings to the empty word.
-- source:
--   Implementation lemma for VHC.YoungControl.graphElection and its cloneBlock definition in the Young voter-control reduction, Fitzsimmons et al., Very Hard Electoral Control Problems, Theorems 9–10, https://arxiv.org/abs/1811.05438.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open CookPvsNP VHC

namespace VHC.YoungControl
theorem clone_profile_encoding_polytime : ∃ f : List Sym → List Sym, PolyTimeComputable f ∧
      (∀ xs : List (ℕ × ℕ × List ℕ), f (Code.code xs) =
        Code.code (xs.map (fun x => x.2.2.flatMap (cloneBlock (x.1+x.2.1) x.1)))) ∧
      ∀ w, (¬ ∃ xs : List (ℕ × ℕ × List ℕ), w = Code.code xs) → f w = [] := by sorry
end VHC.YoungControl
