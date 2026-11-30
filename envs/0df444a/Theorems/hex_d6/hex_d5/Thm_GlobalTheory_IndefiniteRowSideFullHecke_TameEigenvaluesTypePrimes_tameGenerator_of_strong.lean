-- Prove2me | Theorems.hex_d6.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameEigenvaluesTypePrimes_tameGenerator_of_strong
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.tameGenerator_of_strong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:16:20.60491+00:00
-- url     : https://prove2.me/theorems/d6d5e318-6da9-5761-a738-9255bb8cc985
-- title:
--   Tame Eigenvalues Type Primes: tame Generator of strong
-- statement:
--   The Tame Eigenvalues Type Primes construction uses the tame Generator of strong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean#L50-L53

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes
open Polynomial Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable (D : D7)

theorem GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.tameGenerator_of_strong (h : TameAtTypePrimeStrong D) : TameGeneratorAtTypePrime D := by sorry
