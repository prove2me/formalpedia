-- Prove2me | Theorems.hex_a2.hex_fa.Thm_GlobalTheory_RingChain_exists_presentation_baseChange
-- name    : GlobalTheory.RingChain.exists_presentation_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:56:18.245039+00:00
-- url     : https://prove2.me/theorems/a2faa101-a972-54f1-8442-ec6bbbd6da65
-- title:
--   Ring Chain: exists presentation base Change
-- statement:
--   The Ring Chain construction uses the exists presentation base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPresentationBaseChange.lean#L31-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPresentationBaseChange.lean#L31-L75

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_f0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.exists_presentation_baseChange : ∀ (A : Type) [CommRing A] (c : A) (Lie : Type) [AddCommGroup Lie] [Module A Lie] [Module.Finite A Lie] [Module.Projective A Lie], ∃ (m₁ r₁ : ℕ) (y : Fin m₁ → Lie) (R : Matrix (Fin m₁) (Fin r₁) A), ∀ (A' : Type) [CommRing A'] [Algebra A A'] (Lie' : Type) [AddCommGroup Lie'] [Module A' Lie'] (eL : A' ⊗[A] Lie ≃ₗ[A'] Lie') (c' : A') (R₁' : Matrix (Fin m₁) (Fin r₁) A'), c' = algebraMap A A' c → R₁' = R.map (algebraMap A A') → ∃ e : ((Fin m₁ → A') ⧸ LinearMap.range (Matrix.mulVecLin R₁')) ≃ₗ[A'] Lie' ⧸ c' • (⊤ : Submodule A' Lie'), ∀ x, e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (∑ i, x i • eL (1 ⊗ₜ y i)) := by sorry
