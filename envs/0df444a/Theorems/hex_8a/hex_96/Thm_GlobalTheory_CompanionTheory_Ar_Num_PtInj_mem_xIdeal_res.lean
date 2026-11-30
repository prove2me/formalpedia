-- Prove2me | Theorems.hex_8a.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtInj_mem_xIdeal_res
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtInj.mem_xIdeal_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:07:30.19302+00:00
-- url     : https://prove2.me/theorems/8a961970-f396-5b65-a8e0-45c6297671c2
-- title:
--   Pt Inj: mem x Ideal res
-- statement:
--   The Pt Inj construction uses the mem x Ideal res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L342-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValMulLeOfCyclicKer.lean#L342-L370

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_23.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderLatticeBaseStatement
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_44.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValMulLeOfCyclicKer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtInj
variable {F : Type} [Field F] {n : ℕ}
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem GlobalTheory.CompanionTheory.Ar.Num.PtInj.mem_xIdeal_res (M : Submodule R ((Fin n → F) → C)) (i : Fin n) (σ₁ : MulChar F R) (t : R) :
    t ∈ xIdeal (stepOrderRes M (flagSub (Pi.basisFun F (Fin n)) i) (Pi.basisFun F (Fin n) i)) σ₁ ↔
      ∃ g ∈ M, ∀ x ∈ flagSub (Pi.basisFun F (Fin n)) ((i : ℕ) + 1),
        g x = algebraMap R C t * algebraMap R C (σ₁ (x i)) := by sorry
