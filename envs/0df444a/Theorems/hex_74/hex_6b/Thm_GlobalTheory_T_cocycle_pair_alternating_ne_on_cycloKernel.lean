-- Prove2me | Theorems.hex_74.hex_6b.Thm_GlobalTheory_T_cocycle_pair_alternating_ne_on_cycloKernel
-- name    : GlobalTheory.T.cocycle_pair_alternating_ne_on_cycloKernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:14:50.515487+00:00
-- url     : https://prove2.me/theorems/746b3a19-bc6b-5d2a-82d4-880037675ff4
-- title:
--   T: cocycle pair alternating ne on cyclo Kernel
-- statement:
--   The T construction uses the cocycle pair alternating ne on cyclo Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CocyclePairAlternatingNeOnCycloKernelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CocyclePairAlternatingNeOnCycloKernelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_72.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairAlternatingNeOnCycloKernel
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairAlternatingNeOnCycloKernelStatement
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cocycle_pair_alternating_ne_on_cycloKernel : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ y ∈ Z1 (Loc.colRep W), ∀ z ∈ Z1 (Loc.colRep (dual1 W)), (∃ g ∈ N0g W, y g ≠ 0) → (∃ g ∈ N0g W, z g ≠ 0) → ∃ g ∈ N0g W, ∃ h ∈ N0g W, om (y h) (z g) ≠ om (y g) (z h) := by sorry
