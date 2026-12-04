-- Prove2me | Theorems.hex_b6.hex_dd.Thm_PI_SchurPlaces_prod_upd_left
-- name    : PI.SchurPlaces.prod_upd_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:46:09.060591+00:00
-- url     : https://prove2.me/theorems/b6dd3ebc-fb43-5a9a-bf4e-bd17fe70ec92
-- title:
--   Schur Places: prod upd left
-- statement:
--   The Schur Places construction uses the prod upd left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ClmEqZeroOfSpan.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ClmEqZeroOfSpan.lean#L31-L38

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
open PI PI.SchurPlaces
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem PI.SchurPlaces.prod_upd_left (y z : ∀ i, V i) (i₀ : ι) (b : V i₀) :
    ∏ i, ⟪Function.update y i₀ b i, z i⟫_ℂ = ⟪b, z i₀⟫_ℂ * ∏ i ∈ Finset.univ.erase i₀, ⟪y i, z i⟫_ℂ := by sorry
