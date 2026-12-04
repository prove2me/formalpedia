-- Prove2me | Theorems.hex_d5.hex_ef.Thm_GlobalTheory_BijPointsIso_charZero_residueField
-- name    : GlobalTheory.BijPointsIso.charZero_residueField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:55:57.234339+00:00
-- url     : https://prove2.me/theorems/d5ef1370-d7d1-5e8e-ace6-ee8cc0d06978
-- title:
--   Bij Points Iso: char Zero residue Field
-- statement:
--   The Bij Points Iso construction uses the char Zero residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIsoOfBijectiveGeomPointsSmoothProjCharZero.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIsoOfBijectiveGeomPointsSmoothProjCharZero.lean#L84-L88

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.BijPointsIso

theorem GlobalTheory.BijPointsIso.charZero_residueField {F : Type} [Field F] [CharZero F] (Y : Var F) (y : Y.X) :
    CharZero (Y.X.residueField y) := by sorry
