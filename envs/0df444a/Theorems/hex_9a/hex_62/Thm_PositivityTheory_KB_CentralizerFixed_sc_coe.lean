-- Prove2me | Theorems.hex_9a.hex_62.Thm_PositivityTheory_KB_CentralizerFixed_sc_coe
-- name    : PositivityTheory.KB.CentralizerFixed.sc_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:28:03.232465+00:00
-- url     : https://prove2.me/theorems/9a62c28e-fd8b-5766-9d19-162b8b798ea3
-- title:
--   Centralizer Fixed: sc coe
-- statement:
--   The Centralizer Fixed construction uses the sc coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L51-L54

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
omit [NumberField L]

theorem PositivityTheory.KB.CentralizerFixed.sc_coe (t : InfinitePlace L → ℝ) (w : InfinitePlace L) :
    (((sc t : Gp L N) w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.scalar (Fin N) ((Real.exp (t w) : ℝ) : ℂ) := by sorry
