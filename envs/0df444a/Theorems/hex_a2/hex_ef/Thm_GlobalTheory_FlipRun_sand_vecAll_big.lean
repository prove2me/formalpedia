-- Prove2me | Theorems.hex_a2.hex_ef.Thm_GlobalTheory_FlipRun_sand_vecAll_big
-- name    : GlobalTheory.FlipRun.sand_vecAll_big
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:23.50647+00:00
-- url     : https://prove2.me/theorems/a2efb042-dab0-5b30-8a50-b719dc812914
-- title:
--   Flip Run: sand vec All big
-- statement:
--   The Flip Run construction uses the sand vec All big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SandwichedFlipRouteThroughSmallEqInvConstRouteBi.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SandwichedFlipRouteThroughSmallEqInvConstRouteBi.lean#L139-L143

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
open scoped TensorProduct

theorem GlobalTheory.FlipRun.sand_vecAll_big {W : G.Weil} (ρ : RealMatch W) (e : AE D) (t : T) (i j : ℕ) (φ d : PureT G (routeBig t i j))
    (h1 : IsLocVec W (.chi i (j + 1)) e (ρ.vX i (j + 1)) φ.1.2 d.1.2) (h2 : IsLocVec W (.mu t (i + 1) j) e (ρ.vT (i + 1) j) φ.2 d.2) :
    VecAll ρ e (routeBig t i j) φ d := by sorry
