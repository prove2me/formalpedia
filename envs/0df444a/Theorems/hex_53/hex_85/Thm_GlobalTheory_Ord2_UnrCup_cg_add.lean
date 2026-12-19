-- Prove2me | Theorems.hex_53.hex_85.Thm_GlobalTheory_Ord2_UnrCup_cg_add
-- name    : GlobalTheory.Ord2.UnrCup.cg_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:15:08.889831+00:00
-- url     : https://prove2.me/theorems/5385730f-d211-5ee5-9464-4c0a87890ca3
-- title:
--   Unr Cup: cg add
-- statement:
--   The Unr Cup construction uses the cg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductUnramifiedClassesVanishes.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductUnramifiedClassesVanishes.lean#L65-L68

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_fd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoCocycleModPowCoboundaryOfFrobeniusSplitStatement
import Definitions.hex_d1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpenSubgroupCochainInvarianceStatement
import Definitions.hex_76.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobeniusPowInvMulMemOpenSubgroupStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishes
import Theorems.hex_28.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_add
import Theorems.hex_85.hex_b6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.UnrCup
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.UnrCup.cg_add {n : ℕ} {a b a' b' : Qbar l} (h : Cg n a b) (h' : Cg n a' b') : Cg n (a + a') (b + b') := by sorry
