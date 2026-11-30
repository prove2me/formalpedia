-- Prove2me | Theorems.hex_8a.hex_e5.Thm_LateralTheory_E_MayerVietorisSequence_schPB
-- name    : LateralTheory.E.MayerVietorisSequence.schPB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:48:11.149975+00:00
-- url     : https://prove2.me/theorems/8ae5be64-a2d8-5888-ad4d-82f50e6cba9d
-- title:
--   Mayer Vietoris Sequence: sch PB
-- statement:
--   The Mayer Vietoris Sequence construction uses the sch PB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L101-L103

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence

theorem LateralTheory.E.MayerVietorisSequence.schPB : SchPB := by sorry
