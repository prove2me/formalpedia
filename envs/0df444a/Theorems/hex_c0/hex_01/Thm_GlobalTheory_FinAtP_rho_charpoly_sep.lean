-- Prove2me | Theorems.hex_c0.hex_01.Thm_GlobalTheory_FinAtP_rho_charpoly_sep
-- name    : GlobalTheory.FinAtP.rho_charpoly_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:40:45.766486+00:00
-- url     : https://prove2.me/theorems/c0011e0b-03e5-56d3-97be-1a81b142af70
-- title:
--   Fin At P: rho charpoly sep
-- statement:
--   The Fin At P construction uses the rho charpoly sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyFormGroupToPadicPointsComponent.lean#L79-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyFormGroupToPadicPointsComponent.lean#L79-L149

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulNormLeOne
import Definitions.hex_82.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceKq
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_5a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
import Definitions.hex_7f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyFormGroupToPadicPointsComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.FinAtP
variable {p : ℕ} [Fact p.Prime]
open Polynomial

theorem GlobalTheory.FinAtP.rho_charpoly_sep (G : HTGroup p) (w : Fin G.m) (y : G.C) (hdeg : (minpoly G.F y).natDegree = G.n)
    (hsep : (minpoly G.F y).Separable) : (G.rho w y).charpoly.Separable := by sorry
