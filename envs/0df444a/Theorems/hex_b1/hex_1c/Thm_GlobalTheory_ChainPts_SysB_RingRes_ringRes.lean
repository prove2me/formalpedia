-- Prove2me | Theorems.hex_b1.hex_1c.Thm_GlobalTheory_ChainPts_SysB_RingRes_ringRes
-- name    : GlobalTheory.ChainPts.SysB.RingRes.ringRes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:43:24.871704+00:00
-- url     : https://prove2.me/theorems/b11cd1e5-00e9-56fe-b40f-535cf5da7572
-- title:
--   Ring Res: ring Res
-- statement:
--   The Ring Res construction uses the ring Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L202-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L202-L264

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingRes
set_option maxHeartbeats 400000

theorem GlobalTheory.ChainPts.SysB.RingRes.ringRes (hM : GlobalTheory.RingChain.MapSt) : GlobalTheory.ChainPts.SysB.RingResSt := by sorry
