-- Prove2me | Theorems.hex_8c.hex_06.Thm_GlobalTheory_WeylDimBound_dim_weyl_dual_bound
-- name    : GlobalTheory.WeylDimBound.dim_weyl_dual_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:22:54.02446+00:00
-- url     : https://prove2.me/theorems/8c064e65-a8ac-5b34-a782-89f7e17df4f2
-- title:
--   Weyl Dim Bound: dim weyl dual bound
-- statement:
--   The Weyl Dim Bound construction uses the dim weyl dual bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBound.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBound.lean#L92-L100

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_12.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBound
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.WeylDimBound

theorem GlobalTheory.WeylDimBound.dim_weyl_dual_bound : ∀ (n : ℕ) (la : Fin n → ℕ), Antitone la →
    (dim la : ℚ) = Formalism.CountingSumsFrames.weylDim n (fun i => (la i : ℤ)) ∧
      (∀ s : ℕ, (∀ i, la i ≤ s) → dim (fun i => s - la (Fin.rev i)) = dim la) ∧
      ∀ w : ℤ, (dim la : ℝ) ≤ ((∑ i, |((la i : ℤ) : ℝ) - w|) + 1) ^ n.choose 2 := by sorry
