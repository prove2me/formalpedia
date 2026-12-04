-- Prove2me | Theorems.hex_8a.hex_b9.Thm_VHC_YoungControl_raw_voter_profiles_encoding_polytime
-- name    : VHC.YoungControl.raw_voter_profiles_encoding_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T00:18:26.92528+00:00
-- url     : https://prove2.me/theorems/8ab94f46-5d77-5e32-b5ab-f03f9926ed43
-- title:
--   Polynomial-time encoding of the two Young voter profiles
-- statement:
--   A deterministic Cook transducer encodes the ordered pair of registered and addable voter profiles in the raw graph election in polynomial time. It preserves the supporter multiplicities, vertex order, and the distinct serials used for both sets of clone rotations. Malformed graph encodings map to the empty word.
-- source:
--   VHC.YoungControl.graphElection in the Young voter-control construction for Very Hard Electoral Control Problems, Theorems 9–10, https://arxiv.org/abs/1811.05438.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

namespace VHC.YoungControl
theorem raw_voter_profiles_encoding_polytime : ∃ f : List Sym → List Sym, CookPvsNP.PolyTimeComputable f ∧
    (∀ x : MemberAddInput, let y := graphElection x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
                           f (Code.code x) = Code.code (y.2.1, y.2.2.1)) ∧
    ∀ w, (¬ ∃ x : MemberAddInput, w = Code.code x) → f w = [] := by sorry
end VHC.YoungControl
