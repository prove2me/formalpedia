-- Prove2me | Theorems.hex_90.hex_df.Thm_GroundTheory_PAdicHodge_WAEval_cXi_toUntiltField
-- name    : GroundTheory.PAdicHodge.WAEval.cXi_toUntiltField
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:08:51.959381+00:00
-- url     : https://prove2.me/theorems/90df5b67-0def-5248-94b7-0b5909bf639f
-- title:
--   WAEval: c Xi to Untilt Field
-- statement:
--   The WAEval construction uses the c Xi to Untilt Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L539-L542
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L539-L542

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Theorems.hex_08.hex_a2.Thm_GroundTheory_PAdicHodge_WittTilt_incl_mem_int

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAEval
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace IsPerfectoidField Laurent
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔍" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
variable {ρ : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.WAEval.cXi_toUntiltField (y : AInf ℂ_[p] p) :
    cXi p ((𝓣).toUntiltField isPrimOne_xi ((𝓣).toUntilt (xi p) ⟨incl ℂ_[p] p y, incl_mem_int y⟩)) =
      ((θ y : normInteger ℂ_[p]) : ℂ_[p]) := by sorry
