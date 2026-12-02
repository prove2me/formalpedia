-- Prove2me | Theorems.hex_74.hex_e4.Thm_GlobalTheory_Et_FreeCech_exactAt_pts
-- name    : GlobalTheory.Et.FreeCech.exactAt_pts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:54.244388+00:00
-- url     : https://prove2.me/theorems/74e4ae58-c3a7-503b-9a67-1513f88e6a9b
-- title:
--   Free Cech: exact At pts
-- statement:
--   The Free Cech construction uses the exact At pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeOnCechNerveExactAt.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeOnCechNerveExactAt.lean#L94-L103

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeOnCechNerveExactAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial GlobalTheory.Et
universe v u
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.FreeCech
variable {U V : Scheme.{0}} (π : V ⟶ U) (W : Scheme.{0})

theorem GlobalTheory.Et.FreeCech.exactAt_pts (R : Type) [CommRing R] (k : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{1} (ULift.{1} R))).obj
      (((Arrow.mk π).cechNerve ⋙ pts W) ⋙ ModuleCat.free (ULift.{1} R))).ExactAt (k + 1) := by sorry
