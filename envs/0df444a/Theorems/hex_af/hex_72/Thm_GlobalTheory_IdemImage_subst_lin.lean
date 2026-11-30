-- Prove2me | Theorems.hex_af.hex_72.Thm_GlobalTheory_IdemImage_subst_lin
-- name    : GlobalTheory.IdemImage.subst_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:19.022681+00:00
-- url     : https://prove2.me/theorems/af720919-5f7d-5029-98c1-8653942dee46
-- title:
--   Idem Image: subst lin
-- statement:
--   The Idem Image construction uses the subst lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmicGroupLawSplitByIdempotent.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmicGroupLawSplitByIdempotent.lean#L50-L53

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_b6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntInv
import Definitions.hex_b9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmicGroupLawSplitByIdempotent
import Theorems.hex_1f.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_subst_lin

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
open GlobalTheory GlobalTheory.IdemImage
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.IdemImage.subst_lin {σ : Type} {m n : ℕ} {s : Fin n → MvPowerSeries σ C} (hs : HasSubst s)
    (N : Matrix (Fin m) (Fin n) C) (a : Fin m) : subst s (lin N a) = ∑ b, N a b • s b := by sorry
