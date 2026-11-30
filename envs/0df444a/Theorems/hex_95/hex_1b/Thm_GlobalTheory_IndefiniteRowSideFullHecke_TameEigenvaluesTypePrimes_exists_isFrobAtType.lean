-- Prove2me | Theorems.hex_95.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameEigenvaluesTypePrimes_exists_isFrobAtType
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.exists_isFrobAtType
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:41:40.070103+00:00
-- url     : https://prove2.me/theorems/951b2316-a13c-463e-92cf-16a7f3464a5b
-- title:
--   Tame Eigenvalues Type Primes: exists is Frob At Type
-- statement:
--   The Tame Eigenvalues Type Primes construction uses the exists is Frob At Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean#L47-L48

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.exists_isFrobAtType (k : Fin 2) (v : D.nd.PlG k) : ∃ φ, IsFrobAtType D k v φ := by sorry
