-- Prove2me | Theorems.hex_64.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_locFree_of_projective
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.locFree_of_projective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:12.468096+00:00
-- url     : https://prove2.me/theorems/64c3b484-2549-4591-b94f-182a98a01ac0
-- title:
--   Loc Free Proj: loc Free of projective
-- statement:
--   The Loc Free Proj construction uses the loc Free of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeOfFiniteProjective.lean#L127-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LocallyFreeOfFiniteProjective.lean#L127-L147

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj
open GlobalTheory.CompanionTheory.Ar.Num TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeProj.locFree_of_projective : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {E : Type} [AddCommGroup E] [Module Ω E] (r : ℕ) (L : Submodule R E), Module.Finite R L → Module.Projective R L → Module.finrank Ω E = r → IsBaseChange Ω L.subtype → LocFree R r L.toAddSubgroup := by sorry
