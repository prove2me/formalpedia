-- Prove2me | Theorems.hex_85.hex_68.Thm_PositivityTheory_KB_CentralizerFixed_emb_scalar_coe
-- name    : PositivityTheory.KB.CentralizerFixed.emb_scalar_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:26:51.369481+00:00
-- url     : https://prove2.me/theorems/8568787f-6dbb-4510-a2b9-41a98c0c6797
-- title:
--   Centralizer Fixed: emb scalar coe
-- statement:
--   The Centralizer Fixed construction uses the emb scalar coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ActLEqOfScalar.lean#L57-L62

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

theorem PositivityTheory.KB.CentralizerFixed.emb_scalar_coe (u : (𝓞 L)ˣ) (w : InfinitePlace L) :
    ((emb L N (GeneralLinearGroup.scalar (Fin N) u) w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.scalar (Fin N) (w.embedding ((u : 𝓞 L) : L)) := by sorry
