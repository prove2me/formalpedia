-- Prove2me | Theorems.hex_b5.hex_74.Thm_GlobalTheory_GenChoice_exists_gen_avoid
-- name    : GlobalTheory.GenChoice.exists_gen_avoid
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T06:18:37.008844+00:00
-- url     : https://prove2.me/theorems/b57452c4-0ff2-59b7-bb34-9a7df3ee9501
-- title:
--   Gen Choice: exists gen avoid
-- statement:
--   The Gen Choice construction uses the exists gen avoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalScalarPrimeToConjPolarisationLattice.lean#L17-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalScalarPrimeToConjPolarisationLattice.lean#L17-L85

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesProductIdealProperOddCoprime
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPeriodIdealLocalGeneratorAtSplitPoint
import Definitions.hex_b3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalScalarPrimeToConjPolarisationLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftLevel
noncomputable section
open GlobalTheory GlobalTheory.GenChoice

theorem GlobalTheory.GenChoice.exists_gen_avoid {R K ι : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (A : FractionalIdeal (nonZeroDivisors R) K) (hA : A ≠ 0) (Qs : Finset ι)
    (Q : ι → Ideal R) (hQ : ∀ i ∈ Qs, (Q i).IsPrime) (hQ0 : ∀ i ∈ Qs, Q i ≠ ⊥) :
    ∃ γ : K, γ ≠ 0 ∧ ∃ s : R, (∀ i ∈ Qs, s ∉ Q i) ∧
      (∀ c ∈ A, ∃ r : R, algebraMap R K r = algebraMap R K s * γ⁻¹ * c) ∧
      algebraMap R K s * γ ∈ A := by sorry
