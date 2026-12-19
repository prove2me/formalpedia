-- Prove2me | Theorems.hex_9a.hex_cb.Thm_UpperTheory_Ru_crystallineComparison_JQ_blocks
-- name    : UpperTheory.Ru.crystallineComparison.JQ.blocks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:01:27.997202+00:00
-- url     : https://prove2.me/theorems/9acb7bcc-7c11-542e-9be1-ba83292a35c9
-- title:
--   JQ: blocks
-- statement:
--   The JQ construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L267-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L267-L324

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_cf.hex_eb.Thm_GlobalTheory_TameLabels_blocks
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst TensorProduct Module Matrix
open UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison GlobalTheory.CrysSubRep
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.JQ

theorem UpperTheory.Ru.crystallineComparison.JQ.blocks (F : Type) {G L : Type} [Field F] [Group G] [Field L] [Algebra F L] {a : ℕ} (c : Fin a → ℕ)
    (A D : G → Matrix (Fin a) (Fin a) L) (ρ₀ ρ : Representation L G (Fin a → L)) (h₀ : ∀ g x, ρ₀ g x = A g *ᵥ x)
    (h : ∀ g x, ρ g x = D g *ᵥ x) (hT : ∀ g, (A g).BlockTriangular c)
    (hD : ∀ g i j, D g i j = if c i = c j then A g i j else 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (C : I → Type) (_ : ∀ i, AddCommGroup (C i)) (_ : ∀ i, Module L (C i))
      (_ : ∀ i, Module F (C i)) (_ : ∀ i, IsScalarTower F L (C i)) (ρC : ∀ i, Representation L G (C i))
      (E : (Fin a → L) ≃ₗ[L] ∀ i, C i),
      (∀ i, Inter ρ (ρC i) (LinearMap.proj i ∘ₗ E.toLinearMap)) ∧ ∀ i, Subq ρ₀ (ρC i) := by sorry
