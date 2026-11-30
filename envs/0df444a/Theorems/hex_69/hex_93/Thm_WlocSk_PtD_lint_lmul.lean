-- Prove2me | Theorems.hex_69.hex_93.Thm_WlocSk_PtD_lint_lmul
-- name    : WlocSk.PtD.lint_lmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:26:01.079486+00:00
-- url     : https://prove2.me/theorems/69935646-d6a5-4882-9684-156e1924ec8c
-- title:
--   Pt D: lint lmul
-- statement:
--   The Pt D construction uses the lint lmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilradicalHalfSumNonneg.lean#L154-L160

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM

theorem WlocSk.PtD.lint_lmul {μ : Measure (Mt k r)} {y : Mat k r} (hy : y ∈ Gr k r)
    (hinv : μ.map (lmulM y) = μ) (F : Mt k r → ℝ≥0∞) :
    ∫⁻ t, F (lmulM y t) ∂μ = ∫⁻ t, F t ∂μ := by sorry
