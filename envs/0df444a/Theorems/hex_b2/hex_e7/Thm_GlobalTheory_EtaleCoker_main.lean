-- Prove2me | Theorems.hex_b2.hex_e7.Thm_GlobalTheory_EtaleCoker_main
-- name    : GlobalTheory.EtaleCoker.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:40.197309+00:00
-- url     : https://prove2.me/theorems/b2e793a2-9ff9-560b-9fc3-0c2f1df3ef7b
-- title:
--   Etale Coker: main
-- statement:
--   The Etale Coker construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLengthCokerOfEtalePuncturedSpectrum.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLengthCokerOfEtalePuncturedSpectrum.lean#L12-L24

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraTraceMapOfCokernelKilledByScalarStatement
import Definitions.hex_a7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRangeStatement
import Definitions.hex_ec.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorMapInjectiveCokerKilledStatement
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemRangeOfSurjectiveLocalizedMapStatement
import Definitions.hex_9b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjectiveStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLengthCokerOfEtalePuncturedSpectrum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleCoker

theorem GlobalTheory.EtaleCoker.main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] (A B : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [CommRing B] [Algebra R B] [Module.Finite R B], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) B)) → ∀ ψ : A →ₐ[R] B, Function.Injective ψ → (∃ s : R, s ≠ 0 ∧ ∀ b : B, s • b ∈ ψ.range) → ∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, x • b ∈ ψ.range := by sorry
