-- Prove2me | Theorems.hex_9d.hex_15.Thm_PositivityTheory_ThKW_LeviParabolicGL_leviGL_mem
-- name    : PositivityTheory.ThKW.LeviParabolicGL.leviGL_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:09.028934+00:00
-- url     : https://prove2.me/theorems/9d15cf8e-31a5-5e25-95bd-1e1ad3b70b22
-- title:
--   Levi Parabolic GL: levi GL mem
-- statement:
--   The Levi Parabolic GL construction uses the levi GL mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L172-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LeviGLInvVal.lean#L172-L182

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_24.hex_66.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_CAFInvol
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
variable {n : ℕ}

theorem PositivityTheory.ThKW.LeviParabolicGL.leviGL_mem (c : R →+* R) (hcc : ∀ x, c (c x) = x) {r : R} (hr : 2 * r = 1) {J : Matrix (Fin n) (Fin n) R}
    (hJ : (J.map c)ᵀ = J) (hJu : IsUnit J.det) (t : GL (Fin n) R) :
    leviGL c hr hJu t ∈ Formalism.UG.UJ c ((Matrix.fromBlocks J 0 0 (-J)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by sorry
