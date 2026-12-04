-- Prove2me | Theorems.hex_cf.hex_eb.Thm_VHC_gnd_reduces_to_independent_delete
-- name    : VHC.gnd_reduces_to_independent_delete
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T02:58:52.360011+00:00
-- url     : https://prove2.me/theorems/cfeb0f87-8a62-5b7c-8096-69cf5af37645
-- title:
--   Generalized node deletion reduces to independent-set member deletion on Cook machines
-- statement:
--   The encoded language of generalized node deletion many-one reduces in polynomial time to independent-set member deletion. The statement covers malformed raw words as well as small and invalid graph instances.
-- source:
--   Complement-and-join construction in the proof of Theorem 8 of Very Hard Electoral Control Problems.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem gnd_reduces_to_independent_delete : CookPvsNP.PolyReducible (langOf GNodeDeletion) (langOf ISMemberDelete) := by sorry
end VHC
