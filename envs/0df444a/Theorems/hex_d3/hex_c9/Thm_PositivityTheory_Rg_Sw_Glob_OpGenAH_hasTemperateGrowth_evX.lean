-- Prove2me | Theorems.hex_d3.hex_c9.Thm_PositivityTheory_Rg_Sw_Glob_OpGenAH_hasTemperateGrowth_evX
-- name    : PositivityTheory.Rg.Sw.Glob.OpGenAH.hasTemperateGrowth_evX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:38:46.348899+00:00
-- url     : https://prove2.me/theorems/d3c99771-dff6-5f3b-b200-b35e29442dec
-- title:
--   Op Gen AH: has Temperate Growth ev X
-- statement:
--   The Op Gen AH construction uses the has Temperate Growth ev X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L71-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/OpGenA.lean#L71-L93

import Definitions.hex_e3.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenSt
import Definitions.hex_c1.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_OpGenA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ContDiff
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.OpGenAH
variable {m n : ℕ}
local notation "EE" => (Fin m → Fin n → ℂ)

theorem PositivityTheory.Rg.Sw.Glob.OpGenAH.hasTemperateGrowth_evX (P : PX m n) : (fun u : EE => evX P u).HasTemperateGrowth := by sorry
