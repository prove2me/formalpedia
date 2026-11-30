-- Prove2me | Theorems.hex_94.hex_69.Thm_GlobalTheory_InertialTypesCmp_lpDim_isoLoc
-- name    : GlobalTheory.InertialTypesCmp.lpDim_isoLoc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:09:53.436938+00:00
-- url     : https://prove2.me/theorems/94690721-56b9-519f-935c-4986c86204e8
-- title:
--   Inertial Types Cmp: lp Dim iso Loc
-- statement:
--   The Inertial Types Cmp construction uses the lp Dim iso Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdmissibleBranchingIffIsBranching.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdmissibleBranchingIffIsBranching.lean#L72-L76

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a6.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_RootMultiplicityCancellation
import Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertialTypesCmp
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.IndefiniteRowSideFullHecke.InertiaTypeCancellation
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
open NumberField IsDedekindDomain Polynomial
variable {R : _root_.Formalism.BasicNotions.Ranks} {H : _root_.Formalism.BasicNotions.Host R} {what₂ : _root_.Formalism.BasicNotions.Rows.Data R} (N : _root_.Formalism.BasicNotions.NData R H what₂) (A : _root_.Formalism.BasicNotions.NAut N)

theorem GlobalTheory.InertialTypesCmp.lpDim_isoLoc (P : List (_root_.Formalism.BasicNotions.Part A.CG)) (w : _root_.Formalism.BasicNotions.PlE H) :
    A.lpDim (_root_.Formalism.MainNotions.N.isoLoc N A P w) = _root_.Formalism.MainNotions.N.rankIso N A P := by sorry
