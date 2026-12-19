-- Prove2me | Theorems.hex_a1.hex_f3.Thm_GlobalTheory_Ord2_UnrCup_inv_ine
-- name    : GlobalTheory.Ord2.UnrCup.inv_ine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:04:47.943376+00:00
-- url     : https://prove2.me/theorems/a1f36ef0-c2d4-5b61-b541-b2a557c13841
-- title:
--   Unr Cup: inv ine
-- statement:
--   The Unr Cup construction uses the inv ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductUnramifiedClassesVanishes.lean#L22-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductUnramifiedClassesVanishes.lean#L22-L46

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_fd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoCocycleModPowCoboundaryOfFrobeniusSplitStatement
import Definitions.hex_d1.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpenSubgroupCochainInvarianceStatement
import Definitions.hex_76.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobeniusPowInvMulMemOpenSubgroupStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductUnramifiedClassesVanishes
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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

theorem GlobalTheory.Ord2.UnrCup.inv_ine : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (c : Coef l) (n : ℕ) (V : R2 Ω l) (H I : Subgroup (G ℚ Ω)) (a : G ℚ Ω → Fin 2 → Qbar l), (∀ s i j, mat V s i j ∈ c.O) → I ≤ H → (∀ s ∈ H, ∀ i ∈ I, s⁻¹ * i * s ∈ I) → Coc1 c n V H a → (∀ i ∈ I, Cv n (a i) 0) → ∀ s ∈ H, ∀ i ∈ I, Cv n (a (s * i)) (a s) ∧ Cv n (mat V i *ᵥ a s) (a s) := by sorry
