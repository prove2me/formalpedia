-- Prove2me | Theorems.hex_a5.hex_2a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolynomialIntegralityJets_not_mem_S
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets.not_mem_S
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:32.940423+00:00
-- url     : https://prove2.me/theorems/a52a510c-0799-5b8b-ad89-010c4315970e
-- title:
--   Polynomial Integrality Jets: not mem S
-- statement:
--   The Polynomial Integrality Jets construction uses the not mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PolynomialIntegralityJets.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PolynomialIntegralityJets.lean#L74-L78

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
open Formalism.BasicNotions Formalism.MainNotions

theorem GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets.not_mem_S {D : D7} {Dx : DivX D} {u : D.what₂.Word} {μ : D.what₂.Tup} {O : GL3Theta.LiftObj D (D.chTw u μ)}
    (h : LevelTie Dx O) (w : D.what₂.places.Pl) : LevFree Dx u μ w ↔ D.what₂.places.resChar w ∉ O.S := by sorry
