-- Prove2me | Theorems.hex_75.hex_7b.Thm_GlobalTheory_LiftHom_liftHom_of_etale_punctured
-- name    : GlobalTheory.LiftHom.liftHom_of_etale_punctured
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:32.138325+00:00
-- url     : https://prove2.me/theorems/757b890c-f220-42ce-8e18-ac6c438c4a9b
-- title:
--   Lift Hom: lift Hom of etale punctured
-- statement:
--   The Lift Hom construction uses the lift Hom of etale punctured property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftHomOfEtalePunctured.lean#L13-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftHomOfEtalePunctured.lean#L13-L89

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_a0.hex_46.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ExistsIsRegularAppendOfModDepthGE
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_07.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoQuotientPowFreeOverRegularLocalRingStatement
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleAwayOfEtaleOffMaximalIdealStatement
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfLeMaximalIdealStatement
import Definitions.hex_7c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepthStatement
import Definitions.hex_83.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfEtalePunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.LiftHom

theorem GlobalTheory.LiftHom.liftHom_of_etale_punctured : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsAdicComplete (maximalIdeal R) R → 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ≠ 0 → ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B] (φ : A →ₐ[R] B ⧸ (Ideal.span {f}).map (algebraMap R B)), ∃ ψ : A →ₐ[R] B, (Ideal.Quotient.mkₐ R ((Ideal.span {f}).map (algebraMap R B))).comp ψ = φ := by sorry
