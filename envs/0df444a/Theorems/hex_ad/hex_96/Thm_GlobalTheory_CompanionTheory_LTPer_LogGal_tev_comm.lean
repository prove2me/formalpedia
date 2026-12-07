-- Prove2me | Theorems.hex_ad.hex_96.Thm_GlobalTheory_CompanionTheory_LTPer_LogGal_tev_comm
-- name    : GlobalTheory.CompanionTheory.LTPer.LogGal.tev_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:29.384396+00:00
-- url     : https://prove2.me/theorems/ad9699b4-40c5-5229-af4d-398f8e7ec920
-- title:
--   Log Gal: tev comm
-- statement:
--   The Log Gal construction uses the tev comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L65-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateSeriesCommuteLinear.lean#L65-L117

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {R A : Type} [CommRing R] [CommRing A]

theorem GlobalTheory.CompanionTheory.LTPer.LogGal.tev_comm (g : R →+* A) (π : R) {q : ℕ} (hq : 2 ≤ q) (φ : PowerSeries R)
    (h0 : PowerSeries.constantCoeff φ = 0)
    (hc : PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) =
      PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ)
    {y : A} {D : ℕ} (hy : y ^ D = 0) :
    tev g (g π * y + y ^ q) D φ = g π * tev g y D φ + tev g y D φ ^ q := by sorry
