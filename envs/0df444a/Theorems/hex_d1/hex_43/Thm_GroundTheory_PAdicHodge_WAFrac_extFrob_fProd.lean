-- Prove2me | Theorems.hex_d1.hex_43.Thm_GroundTheory_PAdicHodge_WAFrac_extFrob_fProd
-- name    : GroundTheory.PAdicHodge.WAFrac.extFrob_fProd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:03:59.743164+00:00
-- url     : https://prove2.me/theorems/d1436b2d-6b68-58f0-ac34-f3760bb891c4
-- title:
--   WAFrac: ext Frob f Prod
-- statement:
--   The WAFrac construction uses the ext Frob f Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L259-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L259-L263

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob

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

theorem GroundTheory.PAdicHodge.WAFrac.extFrob_fProd (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    (frob ℂ_[p] p).extFrob ρ0 (fInf P0 ρ0).prod =
      (fInf (frobPt P0) ((frob ℂ_[p] p).powRadius ρ0)).prod := by sorry
