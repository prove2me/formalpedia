-- Prove2me | Theorems.hex_74.hex_b7.Thm_GlobalTheory_StdFrames_exists_decomp_chainSpace_definite_add_normalFrame
-- name    : GlobalTheory.StdFrames.exists_decomp_chainSpace_definite_add_normalFrame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:02:49.483992+00:00
-- url     : https://prove2.me/theorems/74b7ca6c-fd3b-5e73-8eec-8849ad96f6d1
-- title:
--   Std Frames: exists decomp chain Space definite add normal Frame
-- statement:
--   The Std Frames construction uses the exists decomp chain Space definite add normal Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L50-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsDecompChainSpaceDefiniteAddNormalFrame.lean#L50-L135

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

theorem GlobalTheory.StdFrames.exists_decomp_chainSpace_definite_add_normalFrame {j : ℕ} (hj : j < D.R.m) {E Ev : ℕ → (D.sp.Y j).V} {z : (D.sp.Y j).V} (hA : IsAuxiliaryHeckeCharacter D j E Ev z)
    (y : (D.sp.Y j).V) :
    ∃ (x : (D.sp.X j).V) (t : Fin (nAux D j) → D.host.E), y = D.sp.iXY j x + ∑ n, t n • normalFr D j E Ev z n := by sorry
