-- Prove2me | Theorems.hex_ae.hex_79.Thm_Formalism_MainNotions_N_K_Topo_continuous_of_entries
-- name    : Formalism.MainNotions.N.K.Topo.continuous_of_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:38:37.619799+00:00
-- url     : https://prove2.me/theorems/ae79f1ff-9af4-5c69-a969-53ccb459613a
-- title:
--   Topo: continuous of entries
-- statement:
--   The Topo construction uses the continuous of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L245-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L245-L265

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
variable {X' d : Type} [Fintype d] [DecidableEq d]

theorem Formalism.MainNotions.N.K.Topo.continuous_of_entries (ℓ : ℕ) (R' : Subalgebra O (X' → Matrix d d (FractionRing O)))
    [TopologicalSpace R'] [IsTopologicalAddGroup R'] (hO : PadicCoeff ℓ O) (hF : FracTop O)
    (hR : IsFGTop O R') {G : Type} [TopologicalSpace G] (u : G → R')
    (hu : ∀ x' a b, Continuous fun g => ((u g : R') : X' → Matrix d d (FractionRing O)) x' a b) :
    Continuous u := by sorry
