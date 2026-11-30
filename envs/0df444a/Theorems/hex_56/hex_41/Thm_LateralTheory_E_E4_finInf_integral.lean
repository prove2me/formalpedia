-- Prove2me | Theorems.hex_56.hex_41.Thm_LateralTheory_E_E4_finInf_integral
-- name    : LateralTheory.E.E4.finInf_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:19:44.351363+00:00
-- url     : https://prove2.me/theorems/5641584b-2316-4208-b8a5-95c91513a74a
-- title:
--   E4: fin Inf integral
-- statement:
--   The E4 construction uses the fin Inf integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFinInfPf.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFinInfPf.lean#L16-L29

import Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf
import Definitions.hex_2d.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinInfPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial

theorem LateralTheory.E.E4.finInf_integral {k B L : Type} [Field k] [CommRing B] [Field L] [Algebra k B] [Algebra k L]
    [Algebra B L] [IsScalarTower k B L] (g : Polynomial k →ₐ[k] B) (hf : g.Finite)
    (K : IntermediateField k L) (hT : algebraMap B L (g X) ∈ K) (b : B) :
    IsIntegral K (algebraMap B L b) := by sorry
