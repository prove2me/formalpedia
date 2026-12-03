-- Prove2me | Theorems.hex_b0.hex_9a.Thm_Formalism_MainNotions_N_K_Topo_rTop_addGroup
-- name    : Formalism.MainNotions.N.K.Topo.rTop_addGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:32.496174+00:00
-- url     : https://prove2.me/theorems/b09adc0b-c6eb-5fd4-9dfa-0f8137da8483
-- title:
--   Topo: r Top add Group
-- statement:
--   The Topo construction uses the r Top add Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L107-L111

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
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [TopologicalSpace O]
variable {X' d : Type} [Fintype d] [DecidableEq d]

theorem Formalism.MainNotions.N.K.Topo.rTop_addGroup (R' : Subalgebra O (X' → Matrix d d (FractionRing O))) [IsTopologicalRing O]
    (hfin : Module.Finite O R') : @IsTopologicalAddGroup R' (rTopology O R') _ := by sorry
