-- Prove2me | Theorems.hex_af.hex_b3.Thm_GlobalTheory_ActFin_DiagPow_eSec_diag
-- name    : GlobalTheory.ActFin.DiagPow.eSec_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:09:59.402469+00:00
-- url     : https://prove2.me/theorems/afb350fe-d2f9-5fef-bda3-41ec5c23e3df
-- title:
--   Diag Pow: e Sec diag
-- statement:
--   The Diag Pow construction uses the e Sec diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalPullbackPowerIsRigidifiedRelAmple.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalPullbackPowerIsRigidifiedRelAmple.lean#L13-L20

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPullbackPowerIsRigidifiedRelAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ActFin GlobalTheory.ActFin.DiagPow

theorem GlobalTheory.ActFin.DiagPow.eSec_diag {S : Scheme.{0}} (A : Over S) [GrpObj A] :
    eSec A ≫ (lift (𝟙 A) (𝟙 A)).left = eSec A ≫ (lift (1 : A ⟶ A) (𝟙 A)).left := by sorry
