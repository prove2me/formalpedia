-- Prove2me | Theorems.hex_a0.hex_5b.Thm_LateralTheory_E_LeafShIsoPf_Sh_LeafSheafIso_of
-- name    : LateralTheory.E.LeafShIsoPf.Sh.LeafSheafIso_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:56:59.792236+00:00
-- url     : https://prove2.me/theorems/a05b5738-7000-5ee1-98d4-d7ed79b51c1e
-- title:
--   Sh: Leaf Sheaf Iso of
-- statement:
--   The Sh construction uses the Leaf Sheaf Iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafIsomorphism/LeafSheafIsoOf.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafIsomorphism/LeafSheafIsoOf.lean#L17-L41

import Definitions.hex_48.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism
import Definitions.hex_53.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafSheafIsoOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf

theorem LateralTheory.E.LeafShIsoPf.Sh.LeafSheafIso_of (hR : LeafSecRep) : LeafSheafIso := by sorry
