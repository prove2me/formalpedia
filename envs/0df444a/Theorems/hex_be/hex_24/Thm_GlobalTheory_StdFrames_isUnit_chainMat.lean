-- Prove2me | Theorems.hex_be.hex_24.Thm_GlobalTheory_StdFrames_isUnit_chainMat
-- name    : GlobalTheory.StdFrames.isUnit_chainMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:02:50.209983+00:00
-- url     : https://prove2.me/theorems/be2484be-1905-5107-b3f7-97183d362b27
-- title:
--   Std Frames: is Unit chain Mat
-- statement:
--   The Std Frames construction uses the is Unit chain Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L177-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L177-L204

import Mathlib
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices GlobalTheory.IdemSupport Formalism.IndefR.Datum Formalism.L2.NTheta GlobalTheory.NormSum.AdLattice Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.StdFrames.isUnit_chainMat {j : ℕ} (hj : j < D.R.m) (γ : GL (Fin (D.sp.X j).rank) (Ef D)) {E Ev : ℕ → (D.sp.Y j).V}
    {z : (D.sp.Y j).V} (hA : IsAuxiliaryHeckeCharacter D j E Ev z) {s : ℕ} (hs : s ≠ 0) : IsUnit (chainMat D j γ E Ev z s) := by sorry
