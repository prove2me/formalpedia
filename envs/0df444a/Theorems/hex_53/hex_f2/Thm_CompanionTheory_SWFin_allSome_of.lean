-- Prove2me | Theorems.hex_53.hex_f2.Thm_CompanionTheory_SWFin_allSome_of
-- name    : CompanionTheory.SWFin.allSome_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:13.552683+00:00
-- url     : https://prove2.me/theorems/53f2ccc0-4deb-5832-ad5d-43a485b059e3
-- title:
--   SWFin: all Some of
-- statement:
--   The SWFin construction uses the all Some of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L10-L17

import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped TensorProduct NumberField.AdeleRing

theorem CompanionTheory.SWFin.allSome_of {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ]
    (h : ∀ (μ : Measure G) [μ.IsHaarMeasure], ∃ D : Set G, IsFundamentalDomain Γ D μ ∧ μ D < ⊤) :
    AllSome (fun μ : Measure G => μ.IsHaarMeasure) fun μ =>
      AllSome (fun D : Set G => IsFundamentalDomain Γ D μ) fun D => μ D < ⊤ := by sorry
