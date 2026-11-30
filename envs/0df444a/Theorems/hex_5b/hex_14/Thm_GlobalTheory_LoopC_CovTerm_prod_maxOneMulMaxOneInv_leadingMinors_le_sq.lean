-- Prove2me | Theorems.hex_5b.hex_14.Thm_GlobalTheory_LoopC_CovTerm_prod_maxOneMulMaxOneInv_leadingMinors_le_sq
-- name    : GlobalTheory.LoopC.CovTerm.prod_maxOneMulMaxOneInv_leadingMinors_le_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:37:12.798352+00:00
-- url     : https://prove2.me/theorems/5b142f35-cbf6-5c7e-9c4f-6caa3fb99514
-- title:
--   Cov Term: prod max One Mul Max One Inv leading Minors le sq
-- statement:
--   The Cov Term construction uses the prod max One Mul Max One Inv leading Minors le sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentStabilizerOfTerm.lean#L260-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeIntegralUnipotentStabilizerOfTerm.lean#L260-L276

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
import Definitions.hex_a3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringOHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_81.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometryStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.CovTerm
open GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {ι : Type} [Fintype ι] (τ : ι → (K →+* ℂ))

theorem GlobalTheory.LoopC.CovTerm.prod_maxOneMulMaxOneInv_leadingMinors_le_sq (hN : ∀ o : 𝓞 K, o ≠ 0 → 1 ≤ ∏ v, ‖τ v o‖) {Z : Matrix (Fin N) (Fin N) K}
    (hZ : EntIn ⊤ Z) :
    ∏ v, ∏ l ∈ Finset.range N, gg2 ‖τ v (leadMinorE Z (l + 1))‖ ≤ PiZ τ Z ^ 2 := by sorry
