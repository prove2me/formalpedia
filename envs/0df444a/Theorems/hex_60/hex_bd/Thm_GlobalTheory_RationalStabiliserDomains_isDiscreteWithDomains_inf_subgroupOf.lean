-- Prove2me | Theorems.hex_60.hex_bd.Thm_GlobalTheory_RationalStabiliserDomains_isDiscreteWithDomains_inf_subgroupOf
-- name    : GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_inf_subgroupOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:50.919171+00:00
-- url     : https://prove2.me/theorems/60bd9551-532b-57c2-8aa1-37f361473af3
-- title:
--   Rational Stabiliser Domains: is Discrete With Domains inf subgroup Of
-- statement:
--   The Rational Stabiliser Domains construction uses the is Discrete With Domains inf subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsCountableDiscreteWithFundDomainsRationalVector.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsCountableDiscreteWithFundDomainsRationalVector.lean#L9-L21

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_0d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCountableDiscreteWithFundDomainsRationalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure MeasureTheory
open GlobalTheory GlobalTheory.RationalStabiliserDomains

theorem GlobalTheory.RationalStabiliserDomains.isDiscreteWithDomains_inf_subgroupOf {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ S : Subgroup G) [Countable Γ] [DiscreteTopology Γ] :
    IsDiscreteWithDomains ((Γ ⊓ S).subgroupOf S) := by sorry
