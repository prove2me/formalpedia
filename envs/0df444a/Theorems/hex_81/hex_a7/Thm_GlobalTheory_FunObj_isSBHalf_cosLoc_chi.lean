-- Prove2me | Theorems.hex_81.hex_a7.Thm_GlobalTheory_FunObj_isSBHalf_cosLoc_chi
-- name    : GlobalTheory.FunObj.isSBHalf_cosLoc_chi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:19:23.196483+00:00
-- url     : https://prove2.me/theorems/81a763a0-a3c9-55fb-91cf-5a1427825276
-- title:
--   Fun Obj: is SBHalf cos Loc chi
-- statement:
--   The Fun Obj construction uses the is SBHalf cos Loc chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumOKEx.lean#L480-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumOKEx.lean#L480-L491

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstantStatement
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvariaStatement
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSupportBoundedByUniformizerPowStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBoundedStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetCosetRepsBoundedHalfPointsStatement
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhatStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.FunObj.isSBHalf_cosLoc_chi {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) (t : T) {e : AE D} (he : IsIdemSum e (locPl G t))
    (N : ℕ) (i : Fin D.R.m) {r : WO (G.pS (.chi i D.R.m)) (G.pT (.chi i D.R.m))} (hr : IsHalf e r) :
    IsSBHalf e (latO (G.pS (.chi i D.R.m)) (G.pT (.chi i D.R.m)) (G.latS (.chi i D.R.m : Pair T) : Set _)
      (G.latT (.chi i D.R.m : Pair T) : Set _) fun _ => True)
      (cosLoc (locPl G t) e (S.B.β i D.R.m) (S.B.β (i + 1) D.R.m) N r) := by sorry
