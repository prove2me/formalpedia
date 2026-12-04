-- Prove2me | Theorems.hex_b0.hex_c1.Thm_GlobalTheory_Proof_EigenvalueCoprimeConjugation_hypotheses_iff
-- name    : GlobalTheory.Proof.EigenvalueCoprimeConjugation.hypotheses_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:05.083333+00:00
-- url     : https://prove2.me/theorems/b0c145a8-f719-5729-82ba-2778be9ba49b
-- title:
--   Eigenvalue Coprime Conjugation: hypotheses iff
-- statement:
--   The Eigenvalue Coprime Conjugation construction uses the hypotheses iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueCoprimeConjugation.lean#L163-L167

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

theorem GlobalTheory.Proof.EigenvalueCoprimeConjugation.hypotheses_iff (σ : D.what₂.FT) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k) :
    (D.ntypes.cuspidal σ ∧ TameGen D.nd (D.nd.plOm.1 (D.naut.plGw k v)) (D.ntypes.tg k v) ∧
      D.nd.l i ≠ D.host.g k ∧ D.what₂.isot (D.nd.j i) σ ≠ ⊥ ∧ D.nd.goodRow σ) ↔ Guard D σ i k := by sorry
