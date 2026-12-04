-- Prove2me | Theorems.hex_b9.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Fl_CMValue_tyPart_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.CMValue.tyPart_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:05:15.99719+00:00
-- url     : https://prove2.me/theorems/b9fc0d69-1683-588d-b1d8-f84c30945353
-- title:
--   CMValue: ty Part smul
-- statement:
--   The CMValue construction uses the ty Part smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrameOpen.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrameOpen.lean#L39-L43

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_9c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TransitionMatrixPeriodFrameStatement
import Definitions.hex_2a.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackEigenPeriodStatement
import Definitions.hex_4d.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsBaseChangeStatement
import Definitions.hex_e2.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameStatement
import Definitions.hex_9d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveZNeZeroStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDetNeZeroLocalBasisCofiniteStatement
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
import Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.CMValue

theorem GlobalTheory.CompanionTheory.Ar.Fl.CMValue.tyPart_smul {E : Type} [Field E] {g : ℕ} (ty : Fin g → (E →+* ℂ)) (τ : E →+* ℂ) (a : ℂ) (z : Fin g → ℂ) :
    tyPart ty τ (a • z) = a • tyPart ty τ z := by sorry
