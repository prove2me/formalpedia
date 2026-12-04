-- Prove2me | Theorems.hex_90.hex_8e.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_pow_eq_one_of_roots
-- name    : GlobalTheory.Proof.EigenvalueCoprimeConjugation.pow_eq_one_of_roots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:09.196907+00:00
-- url     : https://prove2.me/theorems/908e1c85-0c07-5cbc-8295-ed331297c2d6
-- title:
--   Eigenvalue Coprime Conjugation: pow eq one of roots
-- statement:
--   The Eigenvalue Coprime Conjugation construction uses the pow eq one of roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L132-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L132-L145

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EigenvalueCoprimeConjugation
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual Formalism.CyclotomicNorms ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.WeilDeligne GlobalTheory.IndefiniteRowSideFullHecke.TameEigenvaluesTypePrimes

theorem GlobalTheory.Proof.EigenvalueCoprimeConjugation.pow_eq_one_of_roots {K : Type} [Field K] {l N m : ℕ} [Fact l.Prime] [CharP K l]
    (M : Matrix (Fin N) (Fin N) K) (s : Multiset K) (hs : ∀ a ∈ s, a ^ m = 1)
    (hM : M.charpoly = (s.map fun a => X - C a).prod) : M ^ (m * l ^ s.card) = 1 := by sorry
