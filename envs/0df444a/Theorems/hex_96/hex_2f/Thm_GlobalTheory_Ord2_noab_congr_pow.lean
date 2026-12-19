-- Prove2me | Theorems.hex_96.hex_2f.Thm_GlobalTheory_Ord2_noab_congr_pow
-- name    : GlobalTheory.Ord2.noab_congr_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:16:52.122796+00:00
-- url     : https://prove2.me/theorems/962f19a8-484d-5256-b7e3-c8d1c77899a0
-- title:
--   Ord2: noab congr pow
-- statement:
--   The Ord2 construction uses the noab congr pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L131-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomPadicIntTrivialOfIrreducibleCompactRep.lean#L131-L199

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
import Definitions.hex_03.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvariance
import Definitions.hex_fc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrreduStatement
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisHomZlLipschitzOfKerLeLinearGroupStatement
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomPadicIntTrivialOfIrreducibleCompactRep
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_8b.hex_89.Thm_GlobalTheory_SmallMat_Sm_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
open GlobalTheory.SmallMat

theorem GlobalTheory.Ord2.noab_congr_pow : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] (r : Γ →* GL (Fin 2) (Qbar l)), Continuous r →
    (∀ g i j, (r g : Matrix (Fin 2) (Fin 2) (Qbar l)) i j ∈ c.O) →
    (∀ g, (r g : Matrix (Fin 2) (Fin 2) (Qbar l)).det ^ 2 = 1) → ∀ g : Γ, ∃ k : ℕ, 0 < k ∧
      (r (g ^ k) : Matrix (Fin 2) (Fin 2) (Qbar l)).det = 1 ∧
      GlobalTheory.SmallMat.Sm ‖((l : ℕ) : Qbar l)‖ ((r (g ^ k) : Matrix (Fin 2) (Fin 2) (Qbar l)) - 1) := by sorry
