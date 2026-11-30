-- Prove2me | Theorems.hex_b9.hex_27.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolynomialIntegralityJets_polyIntegral_applyAt0
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets.polyIntegral_applyAt0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:37.520148+00:00
-- url     : https://prove2.me/theorems/b9271aea-9720-5b74-855f-b87ce6355c87
-- title:
--   Polynomial Integrality Jets: poly Integral apply At0
-- statement:
--   The Polynomial Integrality Jets construction uses the poly Integral apply At0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PolynomialIntegralityJets.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PolynomialIntegralityJets.lean#L80-L92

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets.polyIntegral_applyAt0 {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 l : ℕ) [Fact l.Prime]
    (F : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (h : JetsIntegral F) (P : MvPolynomial (KM.XZ Lt N0 N1) ℤ) :
    PolyIntegral (KM.applyAt0 N0 N1 l F P) := by sorry
