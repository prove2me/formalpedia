-- Prove2me | Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ChgGen_tau_conj
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.ChgGen.tau_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:07:01.726633+00:00
-- url     : https://prove2.me/theorems/5ffd0780-523b-5fda-8774-272dcf2ee7ef
-- title:
--   Chg Gen: tau conj
-- statement:
--   The Chg Gen construction uses the tau conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TransitionMatrixPeriodFrame.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TransitionMatrixPeriodFrame.lean#L16-L18

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDetNeZeroLocalBasisCofiniteStatement
import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Definitions.hex_3f.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TransitionMatrixPeriodFrame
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
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ChgGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.ChgGen.tau_conj (τ : E →+* ℂ) (a : E) : τ (IsCMField.complexConj E a) = ComplexEmbedding.conjugate τ a := by sorry
