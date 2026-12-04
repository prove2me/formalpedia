-- Prove2me | Theorems.hex_49.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Flat_dvd_absNorm_placeOf
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.dvd_absNorm_placeOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:37.123942+00:00
-- url     : https://prove2.me/theorems/49007859-2638-5ae4-b881-551a2688607a
-- title:
--   Flat: dvd abs Norm place Of
-- statement:
--   The Flat construction uses the dvd abs Norm place Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/NormEqOneOfValuationEqOne.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/NormEqOneOfValuationEqOne.lean#L66-L71

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_e4.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsPowPrincipal
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_NormEqOneOfValuationEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CompanionTheory.Ar.Flat.dvd_absNorm_placeOf (κ : F →+* ℂ_[p]) :
    p ∣ Ideal.absNorm (placeOf κ).asIdeal := by sorry
