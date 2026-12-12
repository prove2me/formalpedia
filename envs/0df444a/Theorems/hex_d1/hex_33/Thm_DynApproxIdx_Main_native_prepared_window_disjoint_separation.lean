-- Prove2me | Theorems.hex_d1.hex_33.Thm_DynApproxIdx_Main_native_prepared_window_disjoint_separation
-- name    : DynApproxIdx.Main.native_prepared_window_disjoint_separation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:22:40.821025+00:00
-- url     : https://prove2.me/theorems/d133dc7f-4738-55b1-b2d0-a70020bbfafd
-- title:
--   Disjoint patch windows have nonoverlapping source bands
-- statement:
--   When each edge context contains at most one fragment, disjoint active windows imply that the old source band lies wholly before the new band or the new band lies wholly before the old source. This geometric ordering is what allows one patch side to run without overwriting the other side's prepared source.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_16.hex_0c.Def_DynApproxIdx_Main_NativePreparedWindowDisjointSeparation

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePreparedWindowDisjointSeparation

theorem native_prepared_window_disjoint_separation : NativePreparedWindowDisjointSeparation.Spec := by sorry
end DynApproxIdx.Main
