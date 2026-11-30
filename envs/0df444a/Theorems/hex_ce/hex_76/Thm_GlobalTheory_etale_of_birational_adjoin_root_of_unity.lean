-- Prove2me | Theorems.hex_ce.hex_76.Thm_GlobalTheory_etale_of_birational_adjoin_root_of_unity
-- name    : GlobalTheory.etale_of_birational_adjoin_root_of_unity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:35:47.49913+00:00
-- url     : https://prove2.me/theorems/ce765aed-d852-5917-9bb7-c503dce10d69
-- title:
--   Global Theory: etale of birational adjoin root of unity
-- statement:
--   The Global Theory construction uses the etale of birational adjoin root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EtaleOfSemilocalDedekindOfBirational.lean#L132-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EtaleOfSemilocalDedekindOfBirational.lean#L132-L179

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial IsLocalRing

theorem GlobalTheory.etale_of_birational_adjoin_root_of_unity (O S : Type*) [CommRing O] [IsDedekindDomain O]
    [IsLocalRing O] [CommRing S] [IsDomain S] [IsLocalRing S] [Algebra O S]
    (hinj : Function.Injective (algebraMap O S))
    {N : ℕ} (hN : 0 < N) (hu : IsUnit (N : O)) {z : S} (hz : z ^ N = 1)
    (π : O) (hπ : π ≠ 0) (hπ' : algebraMap O S π ∈ maximalIdeal S)
    (hfr : ∀ x : S, ∃ a ∈ Algebra.adjoin O {z}, ∃ b ∈ Algebra.adjoin O {z}, b ≠ 0 ∧ x * b = a) :
    Algebra.Etale O S := by sorry
