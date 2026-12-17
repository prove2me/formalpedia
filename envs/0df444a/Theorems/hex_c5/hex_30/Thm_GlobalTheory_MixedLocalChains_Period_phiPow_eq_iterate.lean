-- Prove2me | Theorems.hex_c5.hex_30.Thm_GlobalTheory_MixedLocalChains_Period_phiPow_eq_iterate
-- name    : GlobalTheory.MixedLocalChains.Period.phiPow_eq_iterate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:59.886771+00:00
-- url     : https://prove2.me/theorems/c5309d00-16d3-56ac-920e-a0ed00d78e33
-- title:
--   Period: phi Pow eq iterate
-- statement:
--   The Period construction uses the phi Pow eq iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodLocalFinImpLocal.lean#L30-L39

import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodLocalFinImpLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.Period
open Finset

theorem GlobalTheory.MixedLocalChains.Period.phiPow_eq_iterate (D : D7) (p : ℕ) [Fact p.Prime] (n : ℕ) (τ : Emb D p) :
    phiPow D n τ = (phiPow D (p := p) 1)^[n] τ := by sorry
