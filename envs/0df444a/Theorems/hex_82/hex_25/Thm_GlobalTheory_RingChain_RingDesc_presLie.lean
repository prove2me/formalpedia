-- Prove2me | Theorems.hex_82.hex_25.Thm_GlobalTheory_RingChain_RingDesc_presLie
-- name    : GlobalTheory.RingChain.RingDesc.presLie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:11:49.731052+00:00
-- url     : https://prove2.me/theorems/82254ac6-d3ab-5f6c-ae0f-9925ded66c18
-- title:
--   Ring Desc: pres Lie
-- statement:
--   The Ring Desc construction uses the pres Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFp.lean#L74-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFp.lean#L74-L96

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
import Definitions.hex_e1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComapFiniteProjectiveSpan
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationDescends
import Definitions.hex_f0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationBaseChange
import Definitions.hex_86.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulAdd
import Definitions.hex_0e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeIff
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Definitions.hex_b6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingDesc

theorem GlobalTheory.RingChain.RingDesc.presLie (p : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (Lie : Type) [AddCommGroup Lie] [Module A Lie]
    [Module.Finite A Lie] [Module.Projective A Lie] : ∃ (m r : ℕ) (R : Matrix (Fin m) (Fin r) B)
      (e : Cok R ≃ₗ[B] (B ⊗[A] Lie) ⧸ (p : B) • (⊤ : Submodule B (B ⊗[A] Lie))),
      ∀ (A' : Type) [CommRing A'] [Algebra A A'] (g : A' →+* B), (∀ a, g (algebraMap A A' a) = algebraMap A B a) →
        ∀ (Lie' : Type) [AddCommGroup Lie'] [Module A' Lie'] (eL : A' ⊗[A] Lie ≃ₗ[A'] Lie') (l : Lie' →ₛₗ[g] B ⊗[A] Lie),
          (∀ y, l (eL (1 ⊗ₜ y)) = 1 ⊗ₜ y) → ∃ (R' : Matrix (Fin m) (Fin r) A')
            (e' : Cok R' ≃ₗ[A'] Lie' ⧸ (p : A') • (⊤ : Submodule A' Lie')), R'.map g = R ∧ ∀ y : Lie',
              ∃ c, e' (Submodule.Quotient.mk c) = Submodule.Quotient.mk y ∧
                e (Submodule.Quotient.mk (piMap g _ c)) = Submodule.Quotient.mk (l y) := by sorry
