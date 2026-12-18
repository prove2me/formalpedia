-- Prove2me | Theorems.hex_83.hex_2f.Thm_GlobalTheory_TwInputs_SmallField_exists_finset_rayIn
-- name    : GlobalTheory.TwInputs.SmallField.exists_finset_rayIn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T09:06:00.398664+00:00
-- url     : https://prove2.me/theorems/832f775b-b8b9-5c64-b5e3-a514c99c1665
-- title:
--   Small Field: exists finset ray In
-- statement:
--   The Small Field construction uses the exists finset ray In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AuxiliaryPrimeNeTypePrime.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AuxiliaryPrimeNeTypePrime.lean#L31-L59

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_7e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryHeckeCharacterTrivialTamePart
import Definitions.hex_91.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlacesOkOfModEqOne
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeightOneMem
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AuxiliaryPrimeNeTypePrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.SmallField

theorem GlobalTheory.TwInputs.SmallField.exists_finset_rayIn (hR : GlobalTheory.NT.RayField) (P : Pre) : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧
    ∀ B : Base, B.toPre = P → (∀ z ∈ S, z ∈ B.fixedCoefficientFieldInComplex) → ∀ C W V S' N G,
      GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.RayIn (assemble B C W V S' N G) (B.host.g 0 * B.host.g 1 * B.host.pde * B.host.pde')
        (embLL0 (assemble B C W V S' N G)).fieldRange := by sorry
