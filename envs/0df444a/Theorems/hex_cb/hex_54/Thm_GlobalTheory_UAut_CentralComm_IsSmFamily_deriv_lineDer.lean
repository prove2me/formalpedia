-- Prove2me | Theorems.hex_cb.hex_54.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_deriv_lineDer
-- name    : GlobalTheory.UAut.CentralComm.IsSmFamily.deriv_lineDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:34:35.707365+00:00
-- url     : https://prove2.me/theorems/cb5479c8-647e-5a6e-aeff-4cdd2f37d79c
-- title:
--   Is Sm Family: deriv line Der
-- statement:
--   The Is Sm Family construction uses the deriv line Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L94-L101

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.CentralComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]

theorem GlobalTheory.UAut.CentralComm.IsSmFamily.deriv_lineDer {u : ℝ → GAd σ J → ℂ} (hu : IsSmFamily σ J u) {γ : ℝ → GAd σ J}
    (hγ : IsRealLine σ J γ) (g : GAd σ J) :
    deriv (fun s => SiegelSet.lineDer γ (u s) g) 0 = SiegelSet.lineDer γ (fun x => deriv (fun s => u s x) 0) g := by sorry
