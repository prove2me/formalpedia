-- Prove2me | Theorems.hex_d7.hex_55.Thm_GlobalTheory_PeriodLattice_primeSpectrum_dual_eq
-- name    : GlobalTheory.PeriodLattice.primeSpectrum_dual_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:35:50.306608+00:00
-- url     : https://prove2.me/theorems/d755ccc5-b223-579b-a499-34651ddf6352
-- title:
--   Period Lattice: prime Spectrum dual eq
-- statement:
--   The Period Lattice construction uses the prime Spectrum dual eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeSpectrumDualEq.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeSpectrumDualEq.lean#L15-L26

import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ec.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualEq
import Theorems.hex_fa.hex_33.Thm_GlobalTheory_CMCurveTest_primeSpectrum_dual_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PeriodLattice
open GlobalTheory.GrpTangent

theorem GlobalTheory.PeriodLattice.primeSpectrum_dual_eq (x y : PrimeSpectrum (DualNumber ℂ)) : x = y := by sorry
