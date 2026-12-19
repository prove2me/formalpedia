-- Prove2me | Theorems.hex_94.hex_75.Thm_GroundTheory_PAdicHodge_WAFrac_ptInf_g
-- name    : GroundTheory.PAdicHodge.WAFrac.ptInf_g
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:04:48.510006+00:00
-- url     : https://prove2.me/theorems/94754d25-5057-55ca-a2c2-a35455b829f0
-- title:
--   WAFrac: pt Inf g
-- statement:
--   The WAFrac construction uses the pt Inf g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L212-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracOrbit.lean#L212-L216

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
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

theorem GroundTheory.PAdicHodge.WAFrac.ptInf_g (Q : ℕ → (𝓣).Pt) (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n) (hs : Tendsto s atTop (𝓝 0))
    (hQ : ∀ n, (𝓣).ptRad (Q n).1 ≤ s n) (ρ0 : Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (ptInf Q s hs0 hs hQ ρ0).g n = (𝓣).normPtExt (Q n).2 ρ0 := by sorry
