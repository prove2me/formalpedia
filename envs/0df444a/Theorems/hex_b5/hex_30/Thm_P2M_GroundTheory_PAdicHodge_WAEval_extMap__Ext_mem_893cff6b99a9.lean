-- Prove2me | Theorems.hex_b5.hex_30.Thm_P2M_GroundTheory_PAdicHodge_WAEval_extMap__Ext_mem_893cff6b99a9
-- name    : P2M_GroundTheory_PAdicHodge_WAEval_extMap__Ext_mem_893cff6b99a9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:09:06.357574+00:00
-- url     : https://prove2.me/theorems/b5300918-11d5-5a16-8f88-b6116a91e277
-- title:
--   P2 M Ground Theory PAdic Hodge WAEval ext Map  Ext mem 893cff6b99a9: P2 M Ground Theory PAdic Hodge WAEval ext Map  Ext mem 893cff6b99a9
-- statement:
--   The P2 M Ground Theory PAdic Hodge WAEval ext Map  Ext mem 893cff6b99a9 construction uses the P2 M Ground Theory PAdic Hodge WAEval ext Map  Ext mem 893cff6b99a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L474-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAEval.lean#L474-L481

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_8c.hex_21.Def_GroundTheory_PAdicHodge_ACrisBdR
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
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
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem P2M_GroundTheory_PAdicHodge_WAEval_extMap__Ext_mem_893cff6b99a9 (σ : Gal(PadicAlgCl p/K)) :
    (galIso σ).extMap ρ ((𝓣).ξExt (xi p) ρ) ∈ Ideal.span {(𝓣).ξExt (xi p) ρ} := by sorry

alias «GroundTheory».«PAdicHodge».«WAEval».«extMap_ξExt_mem» := P2M_GroundTheory_PAdicHodge_WAEval_extMap__Ext_mem_893cff6b99a9
