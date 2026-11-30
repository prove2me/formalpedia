-- Prove2me | Theorems.hex_b0.hex_ed.Thm_GlobalTheory_KZ_Comp_ssbb_of_ssPotB
-- name    : GlobalTheory.KZ.Comp.ssbb_of_ssPotB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:19:41.028785+00:00
-- url     : https://prove2.me/theorems/b0edff92-0849-44d5-a3a0-ff6fe6be4d09
-- title:
--   Comp: ssbb of ss Pot B
-- statement:
--   The Comp construction uses the ssbb of ss Pot B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleTensorOfSemisimplePotentials.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimpleTensorOfSemisimplePotentials.lean#L36-L50

import Mathlib
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleHeckePolyTransportRingEquivStatement
import Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialSpanHeckeLetterStableStatement
import Definitions.hex_99.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemKummerStatement
import Definitions.hex_19.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraPotentialOfMemVBStatement
import Definitions.hex_e0.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRelatedPairFstEqZeroOfTrivialStatement
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimpleTensorOfSemisimplePotentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Comp

theorem GlobalTheory.KZ.Comp.ssbb_of_ssPotB : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), Function.Injective ε → (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (N l w : ℕ) [Fact l.Prime], l ≠ 2 → 5 ≤ N → Nat.Coprime N l → Odd w → ∀ {E : Type} [Field E] [Algebra ℤ_[l] E] (ι : E ≃+* ℂ) (lam : Letter → E), SSPotB N l w (fun T => ι (lam T)) → X.SSBB N l w E lam := by sorry
