-- Prove2me | Theorems.hex_b1.hex_e5.Thm_UpperTheory_V_UnitaryThreeInertia_rig_diag
-- name    : UpperTheory.V.UnitaryThreeInertia.rig_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:41.294979+00:00
-- url     : https://prove2.me/theorems/b1e587b2-ee4f-51cb-9e88-c099873a5146
-- title:
--   Unitary Three Inertia: rig diag
-- statement:
--   The Unitary Three Inertia construction uses the rig diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RigDiag.lean#L23-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RigDiag.lean#L23-L112

import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_0e.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RigDiag
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Aut UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.rig_diag :
    ∀ {O K D : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] [Group D] (η : D →* ℤˣ) (Ψ : D →* Oˣ) (I : Subgroup D) (r : D →* GG 3 K) (y : D → Matrix (Fin 3) (Fin 3) K) (r' : D →* GG 3 (DualNumber K)) (h : GL (Fin 3) (DualNumber K)), (∀ s ∈ I, η s = 1) → HasMult η r → IsDeform ((GG.map (algebraMap K (DualNumber K))).comp r) (fun g => (y g).map (TrivSqZeroExt.inr : K → DualNumber K)) r' → DiagIn η Ψ I r' h → ∃ X, ∀ s ∈ I, y s = adRep r s X - X := by sorry
