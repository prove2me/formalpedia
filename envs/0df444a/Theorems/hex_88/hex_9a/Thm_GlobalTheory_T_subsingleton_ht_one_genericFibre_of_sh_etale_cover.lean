-- Prove2me | Theorems.hex_88.hex_9a.Thm_GlobalTheory_T_subsingleton_ht_one_genericFibre_of_sh_etale_cover
-- name    : GlobalTheory.T.subsingleton_ht_one_genericFibre_of_sh_etale_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:10.245063+00:00
-- url     : https://prove2.me/theorems/889ab688-d0f0-5cdc-870e-10a6824f573a
-- title:
--   T: subsingleton ht one generic Fibre of sh etale cover
-- statement:
--   The T construction uses the subsingleton ht one generic Fibre of sh etale cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyGenericFibreHenselLineSubsingStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistCohomologyGenericFibreHenselLineSubsingStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ab.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyGenericFibreHenselLineSubsing
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_f0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyGenericFibreHenselLineSubsingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.subsingleton_ht_one_genericFibre_of_sh_etale_cover : ∀ (q : ℕ) [NeZero q] (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T], AIC T → IsUnit (q : T) → ∀ (A : Type) [CommRing A] [Algebra (Polynomial T) A] [Algebra T A] [IsScalarTower T (Polynomial T) A], SH A → (∀ a : A, ∃ (E : Type) (_ : CommRing E) (_ : Algebra (Polynomial T) E) (_ : Algebra.Etale (Polynomial T) E) (φ : E →ₐ[Polynomial T] A), a ∈ φ.range) → ∀ i : ℤ, Subsingleton (Ht q (sp (TensorProduct T (FractionRing T) A)) 1 i) := by sorry
