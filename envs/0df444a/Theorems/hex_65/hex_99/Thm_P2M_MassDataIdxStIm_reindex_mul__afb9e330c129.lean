-- Prove2me | Theorems.hex_65.hex_99.Thm_P2M_MassDataIdxStIm_reindex_mul__afb9e330c129
-- name    : P2M_MassDataIdxStIm_reindex_mul__afb9e330c129
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:13:56.941026+00:00
-- url     : https://prove2.me/theorems/6599de7b-b377-55ff-bd09-aa04ae694f09
-- title:
--   P2 M Mass Data Idx St Im reindex mul  afb9e330c129: P2 M Mass Data Idx St Im reindex mul  afb9e330c129
-- statement:
--   The P2 M Mass Data Idx St Im reindex mul  afb9e330c129 construction uses the P2 M Mass Data Idx St Im reindex mul  afb9e330c129 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSsubIffSG.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSsubIffSG.lean#L13-L16

import Definitions.hex_5a.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffFlagC
import Definitions.hex_c6.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffSG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3 Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MassDataIdxSpl
open scoped TensorProduct
variable {F E R : Type} [Field F] [Field E] [Algebra F E] [Field R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (θ : R ⊗[F] E ≃ₐ[R] R × R)

theorem P2M_MassDataIdxStIm_reindex_mul__afb9e330c129 {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin n ≃ ι) (A B : Matrix (Fin n) (Fin n) R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by sorry

alias «MassDataIdxStIm».«reindex_mul'» := P2M_MassDataIdxStIm_reindex_mul__afb9e330c129
