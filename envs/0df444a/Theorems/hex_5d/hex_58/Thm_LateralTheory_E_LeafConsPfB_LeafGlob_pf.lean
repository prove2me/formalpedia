-- Prove2me | Theorems.hex_5d.hex_58.Thm_LateralTheory_E_LeafConsPfB_LeafGlob_pf
-- name    : LateralTheory.E.LeafConsPfB.LeafGlob_pf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:05.495269+00:00
-- url     : https://prove2.me/theorems/5d5865dc-d315-52d2-a9be-79dd174623c8
-- title:
--   Leaf Cons Pf B: Leaf Glob pf
-- statement:
--   The Leaf Cons Pf B construction uses the Leaf Glob pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfB.lean#L65-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConsPfB.lean#L65-L93

import Definitions.hex_25.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPf
import Definitions.hex_62.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfA
import Definitions.hex_57.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafConsPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafConsPfB
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafConsPfA

theorem LateralTheory.E.LeafConsPfB.LeafGlob_pf : LateralTheory.E.LeafConsPf.LeafGlob := by sorry
