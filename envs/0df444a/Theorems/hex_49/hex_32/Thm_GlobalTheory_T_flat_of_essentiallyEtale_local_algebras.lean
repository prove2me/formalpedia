-- Prove2me | Theorems.hex_49.hex_32.Thm_GlobalTheory_T_flat_of_essentiallyEtale_local_algebras
-- name    : GlobalTheory.T.flat_of_essentiallyEtale_local_algebras
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:59.832741+00:00
-- url     : https://prove2.me/theorems/4932809d-1207-5068-8dc8-d6f93762ad3d
-- title:
--   T: flat of essentially Etale local algebras
-- statement:
--   The T construction uses the flat of essentially Etale local algebras property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfEssentiallyEtaleLocalAlgebrasStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatOfEssentiallyEtaleLocalAlgebrasStatement.lean#L5-L6

import Mathlib
import Definitions.hex_af.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebras
import Definitions.hex_8a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfEssentiallyEtaleLocalAlgebrasStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_of_essentiallyEtale_local_algebras : ∀ (R L₁ L₂ : Type) [CommRing R] [CommRing L₁] [CommRing L₂] [Algebra R L₁] [Algebra R L₂] [Algebra L₁ L₂] [IsScalarTower R L₁ L₂], (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] L₁)) → (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] L₂)) → Module.Flat L₁ L₂ := by sorry
