-- Prove2me | Theorems.hex_84.hex_ee.Thm_PositivityTheory_ThKW_LeviParabolicGL_L_unitary
-- name    : PositivityTheory.ThKW.LeviParabolicGL.L_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:16.000525+00:00
-- url     : https://prove2.me/theorems/84ee5390-ee57-59e9-b27d-21be7d787046
-- title:
--   Levi Parabolic GL: L unitary
-- statement:
--   The Levi Parabolic GL construction uses the L unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L79-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L79-L132

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem PositivityTheory.ThKW.LeviParabolicGL.L_unitary (c : R →+* R) (hcc : ∀ x, c (c x) = x) {r : R} (hr : 2 * r = 1) {J : Matrix ι ι R}
    (hJ : (J.map c)ᵀ = J) (hJu : IsUnit J.det) (a b : Matrix ι ι R) (hba : b * a = 1) :
    ((L c r J a b).map c)ᵀ * Matrix.fromBlocks J 0 0 (-J) * L c r J a b = Matrix.fromBlocks J 0 0 (-J) := by sorry
