-- Prove2me | Theorems.hex_58.hex_3a.Thm_GlobalTheory_Ord2_GwCount_dual_classes_unbounded
-- name    : GlobalTheory.Ord2.GwCount.dual_classes_unbounded
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T18:33:19.243286+00:00
-- url     : https://prove2.me/theorems/583a44e0-8fe9-519b-ac65-79fa89f9bddc
-- title:
--   Gw Count: dual classes unbounded
-- statement:
--   The Gw Count construction uses the dual classes unbounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualSelmerClassesUnboundedOrder.lean#L16-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualSelmerClassesUnboundedOrder.lean#L16-L99

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_63.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisCocycleIntegralAfterScalingStatement
import Definitions.hex_25.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonzeroClassBoundedTorsionStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocycleVanishesOnKerToGSOfInertiaCoboundaryStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotCongruentZeroIntCastMulPrimePowStatement
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualCocyclesModPrimePowUnramifiedOutsideSBouStatement
import Definitions.hex_36.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBoundStatement
import Definitions.hex_c3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenbergWilesDualSelmerLowerBoundModPrimePowStatement
import Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualSelmerClassesUnboundedOrder
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwCount

theorem GlobalTheory.Ord2.GwCount.dual_classes_unbounded : GlobalTheory.Mem.LiteralAutomorphy.LitCoh → ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ¬ GrZero W A → ∃ c : Coef l, (∀ s i j, mat W s i j ∈ c.O) ∧ ∀ m : ℕ, ∃ (n : ℕ) (z : G ℚ Ω → Fin 2 → Qbar l), Coc1 c n (dual1 W) ⊤ z ∧ (∀ a ∈ (toGS Ω (S : Set Pl)).ker, Cv n (z a) 0) ∧ (∀ q ∈ S, ((l : ℕ) : 𝓞 ℚ) ∉ q.asIdeal → ∃ B : ValuationSubring Ω, IsPlaceOver B q ∧ Cob1 c n (dual1 W) (Ine (F := ℚ) B) z) ∧ (∃ x ∈ c.O, ∀ s ∈ Dec (F := ℚ) A, Cg n (z s 1) (mat (dual1 W) s 1 1 * x - x)) ∧ ¬ Cob1 c n (dual1 W) ⊤ (fun s => ((l : ℕ) : Qbar l) ^ m • z s) := by sorry
