-- Prove2me | Theorems.hex_5c.hex_cf.Thm_GlobalTheory_OnCoord_orth_good_sub_proj
-- name    : GlobalTheory.OnCoord.orth_good_sub_proj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:39.526602+00:00
-- url     : https://prove2.me/theorems/5ccfdbde-c02e-5342-9b6e-1a4864cc6284
-- title:
--   On Coord: orth good sub proj
-- statement:
--   The On Coord construction uses the orth good sub proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthGoodSubProj.lean#L35-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrthGoodSubProj.lean#L35-L68

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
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
open GlobalTheory GlobalTheory.OnCoord
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Cx
open GlobalTheory.FormTies GlobalTheory.OnTies
open GlobalTheory.OntoChain (coordMap thetaMat thetaOp liftLvl liftSub supLat Mir mirIncl uni mirToGL)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}

theorem GlobalTheory.OnCoord.orth_good_sub_proj (h : BlockHyp B ℓ v0 s) (hZ : ∀ g, Z.map (B.r g) ≤ Z)
    (x : Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ) → K) {z : Fin B.S.dim → K} (hz : z ∈ B.coord Z) :
    hform B.S.H z ((B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec ((B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X)).mulVec x) -
      (B.fE ℓ Z).mulVec ((B.lPr ℓ Z).mulVec x)) = 0 := by sorry
