-- Prove2me | Theorems.hex_81.hex_4d.Thm_GlobalTheory_AmbBlockDecomp_sum_ind_block
-- name    : GlobalTheory.AmbBlockDecomp.sum_ind_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:48:55.139273+00:00
-- url     : https://prove2.me/theorems/814d2cec-b347-584a-8b2a-fe3d2848859e
-- title:
--   Amb Block Decomp: sum ind block
-- statement:
--   The Amb Block Decomp construction uses the sum ind block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientJumpBlockOfAdmissibleDecomposition.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientJumpBlockOfAdmissibleDecomposition.lean#L11-L30

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_bf.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockEOfIsBlockSum
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientJumpBlockOfAdmissibleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmbBlockDecomp
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem GlobalTheory.AmbBlockDecomp.sum_ind_block (t : ℕ) (a : ℤ) :
    (∑ c ∈ Finset.Icc 1 t, (if a = (c : ℤ) - 1 then (1 : ℤ) else 0)) =
      if 0 ≤ a ∧ a < t then 1 else 0 := by sorry
