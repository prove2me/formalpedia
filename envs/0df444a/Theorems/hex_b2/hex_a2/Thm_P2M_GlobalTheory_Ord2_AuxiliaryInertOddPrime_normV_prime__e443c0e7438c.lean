-- Prove2me | Theorems.hex_b2.hex_a2.Thm_P2M_GlobalTheory_Ord2_AuxiliaryInertOddPrime_normV_prime__e443c0e7438c
-- name    : P2M_GlobalTheory_Ord2_AuxiliaryInertOddPrime_normV_prime__e443c0e7438c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:18:15.123592+00:00
-- url     : https://prove2.me/theorems/b2a249f1-7cdb-51f7-a525-5a28c0459ff8
-- title:
--   P2 M Global Theory Ord2 Auxiliary Inert Odd Prime norm V prime  e443c0e7438c: P2 M Global Theory Ord2 Auxiliary Inert Odd Prime norm V prime  e443c0e7438c
-- statement:
--   The P2 M Global Theory Ord2 Auxiliary Inert Odd Prime norm V prime  e443c0e7438c construction uses the P2 M Global Theory Ord2 Auxiliary Inert Odd Prime norm V prime  e443c0e7438c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAuxiliaryPrimeFrobeniusNearCommutator.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAuxiliaryPrimeFrobeniusNearCommutator.lean#L147-L157

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_6b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAuxiliaryPrimeFrobeniusNearCommutator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.AuxiliaryInertOddPrime

theorem P2M_GlobalTheory_Ord2_AuxiliaryInertOddPrime_normV_prime__e443c0e7438c (v : Pl) : (normV v).Prime := by sorry

alias «GlobalTheory».«Ord2».«AuxiliaryInertOddPrime».«normV_prime'» := P2M_GlobalTheory_Ord2_AuxiliaryInertOddPrime_normV_prime__e443c0e7438c
