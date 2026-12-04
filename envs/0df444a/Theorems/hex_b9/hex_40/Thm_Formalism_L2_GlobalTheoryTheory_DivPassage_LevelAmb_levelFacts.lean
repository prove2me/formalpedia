-- Prove2me | Theorems.hex_b9.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_levelFacts
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.levelFacts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:59:51.136314+00:00
-- url     : https://prove2.me/theorems/b94015c2-b4c1-536c-9d9f-2a85d58a1b34
-- title:
--   Level Amb: level Facts
-- statement:
--   The Level Amb construction uses the level Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L75-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L75-L157

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
open Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.levelFacts [IsTotallyComplex K] {D : ℕ} (ι : Matrix (Fin A.Dg) (Fin D) K) (ep : Matrix (Fin A.Dg) (Fin A.Dg) K)
    (h : ℕ) (XE : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ) (RR : Submodule (𝓞 K) (Fin D → K))
    (hF : A.FramesG) (hL : A.LatG) (hE : A.EmbAt ι ep h XE) (hS : A.SandAt ι ep h RR) (hh : 0 < h)
    (hne : A.partLat ep ≠ ⊥) :
    A.img ι RR ≠ ⊥ ∧
    Formalism.HN.muDef (Pi.basisFun K (Fin D)) XE RR =
      Formalism.HN.muDef (Pi.basisFun K (Fin A.Dg)) (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg) (A.img ι RR) ∧
    Formalism.HN.muMaxDef (Pi.basisFun K (Fin D)) XE RR =
      Formalism.HN.muMaxDef (Pi.basisFun K (Fin A.Dg)) (Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt h) A.Xg) (A.img ι RR) ∧
    Formalism.HN.muDef (Pi.basisFun K (Fin D)).dualBasis (Formalism.HN.dualFrame XE) (Formalism.HN.dualLat RR) =
      - Formalism.HN.muDef (Pi.basisFun K (Fin D)) XE RR := by sorry
