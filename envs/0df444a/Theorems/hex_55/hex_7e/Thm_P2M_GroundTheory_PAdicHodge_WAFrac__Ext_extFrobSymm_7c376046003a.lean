-- Prove2me | Theorems.hex_55.hex_7e.Thm_P2M_GroundTheory_PAdicHodge_WAFrac__Ext_extFrobSymm_7c376046003a
-- name    : P2M_GroundTheory_PAdicHodge_WAFrac__Ext_extFrobSymm_7c376046003a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:03:59.814652+00:00
-- url     : https://prove2.me/theorems/557e2036-0b1d-535a-a83b-097fbee0e309
-- title:
--   P2 M Ground Theory PAdic Hodge WAFrac  Ext ext Frob Symm 7c376046003a: P2 M Ground Theory PAdic Hodge WAFrac  Ext ext Frob Symm 7c376046003a
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAFrac  Ext ext Frob Symm 7c376046003a construction uses the P2 M Ground Theory PAdic Hodge WAFrac  Ext ext Frob Symm 7c376046003a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L419-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L419-L427

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p

theorem P2M_GroundTheory_PAdicHodge_WAFrac__Ext_extFrobSymm_7c376046003a (Q : (𝓣).Pt) (τ : Set.Ioo (0 : ℝ) 1) :
    (frob ℂ_[p] p).extFrobSymm τ ((𝓣).ξExt (frobPt Q).1 τ) =
      (𝓣).ξExt Q.1 ((frob ℂ_[p] p).rootRadius τ) := by sorry

alias «GroundTheory».«PAdicHodge».«WAFrac».«ξExt_extFrobSymm» := P2M_GroundTheory_PAdicHodge_WAFrac__Ext_extFrobSymm_7c376046003a
