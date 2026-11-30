-- Prove2me | Theorems.hex_6f.hex_c9.Thm_GlobalTheory_flat_of_essEtale
-- name    : GlobalTheory.flat_of_essEtale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:21.111665+00:00
-- url     : https://prove2.me/theorems/6fc9ce3d-c7d3-4d32-93d1-cf07fb947f70
-- title:
--   Global Theory: flat of ess Etale
-- statement:
--   The Global Theory construction uses the flat of ess Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfEssentiallyEtaleLocalAlgebras.lean#L31-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfEssentiallyEtaleLocalAlgebras.lean#L31-L49

import Mathlib
import Definitions.hex_49.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAwayStatement
import Definitions.hex_af.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebras
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.flat_of_essEtale : ∀ (R L₁ L₂ : Type) [CommRing R] [CommRing L₁] [CommRing L₂] [Algebra R L₁] [Algebra R L₂] [Algebra L₁ L₂] [IsScalarTower R L₁ L₂], (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] L₁)) → (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] L₂)) → Module.Flat L₁ L₂ := by sorry
