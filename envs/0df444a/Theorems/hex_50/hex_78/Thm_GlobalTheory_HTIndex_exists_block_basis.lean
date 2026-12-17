-- Prove2me | Theorems.hex_50.hex_78.Thm_GlobalTheory_HTIndex_exists_block_basis
-- name    : GlobalTheory.HTIndex.exists_block_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:44:14.846694+00:00
-- url     : https://prove2.me/theorems/50789d36-6682-5832-918e-82635af97bf1
-- title:
--   HTIndex: exists block basis
-- statement:
--   The HTIndex construction uses the exists block basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L55-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIndexRelOfHasSigFrames.lean#L55-L124

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.IndexIdeal
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HTIndex
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {v : Valuation C ℝ≥0}

theorem GlobalTheory.HTIndex.exists_block_basis (hv : v.Integers O) {p q : ℕ} {L : Submodule O U} {u : Fin p → U} {u' : Fin q → U}
    {I : Ideal O} (hI : HasIndex C (p + q) L (Submodule.span O (Set.range u) ⊔ Submodule.span O (Set.range u')) I) :
    ∃ (g₁ : Matrix (Fin p) (Fin p) C) (g' : Matrix (Fin q) (Fin p) C) (g₂ : Matrix (Fin q) (Fin q) C) (d : O),
      LinearIndependent C u ∧ algebraMap O C d * (g₁.det * g₂.det) = 1 ∧ Ideal.span {d} = I ∧
      Submodule.span O (Set.range fun i => ∑ j, g₁ i j • u j) =
        L ⊓ (Submodule.span C (Set.range u)).restrictScalars O ∧
      Submodule.span O (Set.range fun i => ∑ j, g₁ i j • u j) ⊔
        Submodule.span O (Set.range fun i => ∑ j, g' i j • u j + ∑ j, g₂ i j • u' j) = L := by sorry
