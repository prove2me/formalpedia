-- Prove2me | Theorems.hex_77.hex_76.Thm_GlobalTheory_IdemImage_coeff_comb_lg
-- name    : GlobalTheory.IdemImage.coeff_comb_lg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:59:52.401161+00:00
-- url     : https://prove2.me/theorems/777637a5-b380-5108-91f6-e1acb025ada8
-- title:
--   Idem Image: coeff comb lg
-- statement:
--   The Idem Image construction uses the coeff comb lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmicGroupLawSplitByIdempotent.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogarithmicGroupLawSplitByIdempotent.lean#L55-L59

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_b6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntInv
import Definitions.hex_b9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmicGroupLawSplitByIdempotent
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

theorem GlobalTheory.IdemImage.coeff_comb_lg {d m n : ℕ} (G : LogFGL v d) (N : Matrix (Fin m) (Fin d) C)
    (L : Matrix (Fin d) (Fin n) C) (a : Fin m) (i : Fin n) :
    coeff (Finsupp.single i 1) (∑ e, N a e • (subst (lin L) (G.lg e) : MvPowerSeries (Fin n) C)) = (N * L) a i := by sorry
