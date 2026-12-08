-- Prove2me | Theorems.hex_d9.hex_90.Thm_GlobalTheory_TwInputs_Move_isNorm_move_iff
-- name    : GlobalTheory.TwInputs.Move.isNorm_move_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:03:16.828946+00:00
-- url     : https://prove2.me/theorems/d9906dec-d36a-531a-a494-40b90db24173
-- title:
--   Move: is Norm move iff
-- statement:
--   The Move construction uses the is Norm move iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtremalVectorMemLowestKType.lean#L234-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtremalVectorMemLowestKType.lean#L234-L249

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarMulSelfOfPair
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatCopyIff
import Definitions.hex_48.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtremalVectorMemLowestKType
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0}

theorem GlobalTheory.TwInputs.Move.isNorm_move_iff (h : CopyTw D D' ι e) {X : RealSide D} {X' : RealSide D'} (m : RealMove X X' ι) {ρ : Setup D.ntw}
    {ρ' : Setup D'.ntw} (hs : SameSetup ρ ρ')
    (hv : ∀ j, FWT.IsChosenExtremalVector X.R.toRealDat j (sg0 D X.A3.A) (X.geo.v₀ j _))
    (hv' : ∀ j, FWT.IsChosenExtremalVector X'.R.toRealDat j (sg0 D' X'.A3.A) (X'.geo.v₀ j _)) (i : D.ntw.Tw) (i' : D'.ntw.Tw)
    (hi : HEq i i') (j : Fin D.R.m) (b : Bool) (ν : ℂ) :
    IsNorm X.R X.geo.v₀ (ρ.B i j b) ν ↔ IsNorm X'.R X'.geo.v₀ (ρ'.B i' (h.cm j) b) ν := by sorry
