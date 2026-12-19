-- Prove2me | Theorems.hex_83.hex_91.Thm_GlobalTheory_Ord2_Unbounded_mulVec_mem
-- name    : GlobalTheory.Ord2.Unbounded.mulVec_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:26:39.820644+00:00
-- url     : https://prove2.me/theorems/839195bb-122f-5bd8-8df6-896f034ff3aa
-- title:
--   Unbounded: mul Vec mem
-- statement:
--   The Unbounded construction uses the mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCocycleLocalConditions.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCocycleLocalConditions.lean#L26-L29

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CohomologyKernelModPrimePowerKilledByFixedPowStatement
import Definitions.hex_ba.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependentStatement
import Definitions.hex_c5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOneStatement
import Definitions.hex_d9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfMem
import Definitions.hex_d4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCocycleLocalConditions
import Theorems.hex_ee.hex_96.Thm_Formalism_HermitianLattices_Ext_L3_HU_mulVec_mem
import Theorems.hex_b6.hex_d4.Thm_GlobalTheory_AdelicUnimod_mulVec_mem
import Theorems.hex_c9.hex_a2.Thm_GlobalTheory_UnitarySwap_mulVec_mem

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Unbounded
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.Unbounded.mulVec_mem (c : Coef l) {M : Matrix (Fin 2) (Fin 2) (Qbar l)} {x : Fin 2 → Qbar l}
    (hM : ∀ i j, M i j ∈ c.O) (hx : ∀ j, x j ∈ c.O) (i : Fin 2) : (M *ᵥ x) i ∈ c.O := by sorry
