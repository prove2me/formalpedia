-- Prove2me | Theorems.hex_89.hex_d3.Thm_GlobalTheory_Ord2_AuxiliaryInertOddPrime_isOpen_stab
-- name    : GlobalTheory.Ord2.AuxiliaryInertOddPrime.isOpen_stab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:53:44.559739+00:00
-- url     : https://prove2.me/theorems/89d35129-b533-56ba-8add-fdc3a646c3f1
-- title:
--   Auxiliary Inert Odd Prime: is Open stab
-- statement:
--   The Auxiliary Inert Odd Prime construction uses the is Open stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAuxiliaryPrimeFrobeniusNearCommutator.lean#L66-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAuxiliaryPrimeFrobeniusNearCommutator.lean#L66-L77

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_6b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAuxiliaryPrimeFrobeniusNearCommutator
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_CongTop_isOpen_stab
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_Mem_VolExists_isOpen_stab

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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

theorem GlobalTheory.Ord2.AuxiliaryInertOddPrime.isOpen_stab (x : Ω) : IsOpen {τ : G ℚ Ω | τ x = x} := by sorry
