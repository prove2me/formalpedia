-- Prove2me | Theorems.hex_8a.hex_ee.Thm_LateralTheory_E_KerLocPf_KerLoc_of
-- name    : LateralTheory.E.KerLocPf.KerLoc_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:08:59.10016+00:00
-- url     : https://prove2.me/theorems/8aeef264-bf23-5501-8e05-3498eddc035d
-- title:
--   Ker Loc Pf: Ker Loc of
-- statement:
--   The Ker Loc Pf construction uses the Ker Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KerLocPf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KerLocPf.lean#L33-L42

import Definitions.hex_03.hex_2e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent
import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory LateralTheory.E LateralTheory.E.KerLocPf

theorem LateralTheory.E.KerLocPf.KerLoc_of (hK : KillKer) (hP : PtsEt) (hT : TruncKer) : KerLoc := by sorry
