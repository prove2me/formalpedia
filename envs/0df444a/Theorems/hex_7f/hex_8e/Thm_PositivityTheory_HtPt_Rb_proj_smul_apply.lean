-- Prove2me | Theorems.hex_7f.hex_8e.Thm_PositivityTheory_HtPt_Rb_proj_smul_apply
-- name    : PositivityTheory.HtPt.Rb.proj_smul_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:40:41.713799+00:00
-- url     : https://prove2.me/theorems/7f8eb51c-ec46-4944-a862-75b50a0ffd15
-- title:
--   Rb: proj smul apply
-- statement:
--   The Rb construction uses the proj smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean#L101-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean#L101-L116

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]

theorem PositivityTheory.HtPt.Rb.proj_smul_apply (χ : MulChar F R) (g : N → C) (hg : g 0 = 0) (a : F) (x : N) :
    proj χ g (a • x) = algebraMap R C (χ a) * proj χ g x := by sorry
