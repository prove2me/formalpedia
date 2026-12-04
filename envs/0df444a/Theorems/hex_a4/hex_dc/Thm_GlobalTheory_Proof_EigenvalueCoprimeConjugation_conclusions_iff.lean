-- Prove2me | Theorems.hex_a4.hex_dc.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_conclusions_iff
-- name    : GlobalTheory.Proof.EigenvalueCoprimeConjugation.conclusions_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:49.736498+00:00
-- url     : https://prove2.me/theorems/a4dcac9f-b129-5045-9e71-e0038b98f184
-- title:
--   Eigenvalue Coprime Conjugation: conclusions iff
-- statement:
--   The Eigenvalue Coprime Conjugation construction uses the conclusions iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L211-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L211-L217

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TameEigenvaluesTypePrimes
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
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
variable (D : D7)

theorem GlobalTheory.Proof.EigenvalueCoprimeConjugation.conclusions_iff {σ : D.what₂.FT} {i : D.nd.Loc} {k : Fin 2} (v : D.nd.PlG k)
    (hg : D.nd.goodRow σ) (hl : D.nd.l i ≠ D.host.g k) :
    (EigenClause D σ i k v ∧ ∃ φ : G D.host.E D.nd.Om, FrobConj D σ i k v φ) ↔
      (TameEigenvalues D σ i k v ∧
        ∃ φ : G D.host.E D.nd.Om, IsFrobAtType D k v φ ∧ FrobConj D σ i k v φ) := by sorry
