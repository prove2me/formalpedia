-- Prove2me | Theorems.hex_7b.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ConstAlg_finite_fieldRange
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.ConstAlg.finite_fieldRange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:38:11.26617+00:00
-- url     : https://prove2.me/theorems/7bc4fe0a-737f-573f-baf3-bc3e9a3e5794
-- title:
--   Const Alg: finite field Range
-- statement:
--   The Const Alg construction uses the finite field Range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionCmValue.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionCmValue.lean#L16-L18

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_7d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCmPeriodEmbeddingStatement
import Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
import Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpenStatement
import Definitions.hex_6e.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDetLogNormStatement
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
import Definitions.hex_8f.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmValue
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ConstAlg

theorem GlobalTheory.CompanionTheory.Ar.Fl.ConstAlg.finite_fieldRange {E : Type} [Field E] [NumberField E] (τ : E →+* ℂ) :
    FiniteDimensional ℚ τ.toRatAlgHom.fieldRange := by sorry
