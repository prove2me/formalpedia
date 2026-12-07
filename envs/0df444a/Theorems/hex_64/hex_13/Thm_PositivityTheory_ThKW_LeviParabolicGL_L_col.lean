-- Prove2me | Theorems.hex_64.hex_13.Thm_PositivityTheory_ThKW_LeviParabolicGL_L_col
-- name    : PositivityTheory.ThKW.LeviParabolicGL.L_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:16.212853+00:00
-- url     : https://prove2.me/theorems/641350d1-3c0b-5d17-a64e-892f0c196267
-- title:
--   Levi Parabolic GL: L col
-- statement:
--   The Levi Parabolic GL construction uses the L col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L63-L77

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LeviParabolicGL
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.ThKW.LeviParabolicGL.L_col (c : R →+* R) {r : R} (hr : 2 * r = 1) (J a b : Matrix ι ι R) :
    L c r J a b * Matrix.fromRows (1 : Matrix ι ι R) (1 : Matrix ι ι R) =
      Matrix.fromRows (1 : Matrix ι ι R) (1 : Matrix ι ι R) * a := by sorry
