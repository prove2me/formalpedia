-- Prove2me | Theorems.hex_c2.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameEigenvaluesTypePrimes_root_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.root_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:02:50.579846+00:00
-- url     : https://prove2.me/theorems/c2933535-ff6c-41b9-ae3a-e1af673d49ab
-- title:
--   Tame Eigenvalues Type Primes: root ne zero
-- statement:
--   The Tame Eigenvalues Type Primes construction uses the root ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TameEigenvaluesTypePrimes.lean#L55-L63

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes.root_ne_zero (σ : D.what₂.FT) (hσ : D.nd.goodRow σ) (k : Fin 2) (v : D.nd.PlG k) :
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    ∀ x ∈ Formalism.CyclotomicNorms.rootsBar (D.nd.lab k σ v), x ≠ 0 := by sorry
