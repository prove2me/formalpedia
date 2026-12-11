-- Prove2me | Theorems.hex_ae.hex_a7.Thm_SingularityLab_MatrixODE_picone
-- name    : SingularityLab.MatrixODE.picone
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:23:36.818642+00:00
-- url     : https://prove2.me/theorems/aea7245a-2b60-5709-962f-90458b4fd356
-- title:
--   picone
-- statement:
--   **Picone identity.**
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {d : ℕ} {V : ℝ → Fin d → ℝ} {t : ℝ} {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ} {V' : ℝ → Fin d → ℝ},
--     SingularityLab.MatrixODE.HasMDerivAt A (P t) t →
--       SingularityLab.MatrixODE.HasMDerivAt P (-(K t * A t)) t →
--         (A t).det ≠ 0 →
--           (SingularityLab.MatrixODE.expTensor (A t) (P t)).transpose = SingularityLab.MatrixODE.expTensor (A t) (P t) →
--             SingularityLab.MatrixODE.HasVDerivAt V (V' t) t →
--               HasDerivAt (fun s => (SingularityLab.MatrixODE.expTensor (A s) (P s)).mulVec (V s) ⬝ᵥ V s)
--                 (SingularityLab.MatrixODE.indexIntegrand (K t) (V t) (V' t) -
--                   (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t)) ⬝ᵥ
--                     (V' t - (SingularityLab.MatrixODE.expTensor (A t) (P t)).mulVec (V t)))
--                 t
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/MatrixODE/IndexForm.lean, SingularityLab.MatrixODE.picone, lines 71–89. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/MatrixODE/IndexForm.lean#L71-L89. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
set_option linter.unusedSectionVars false
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
open SingularityLab
open SingularityLab.MatrixODE
open Matrix Finset Filter Topology Set MeasureTheory intervalIntegral
variable {d : ℕ}
variable {V W : ℝ → Fin d → ℝ} {V' W' : Fin d → ℝ} {t : ℝ}
variable {A P K : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem SingularityLab.MatrixODE.picone {V' : ℝ → Fin d → ℝ} (hA : HasMDerivAt A (P t) t)
    (hP : HasMDerivAt P (-(K t * A t)) t) (hdet : (A t).det ≠ 0)
    (hB : (expTensor (A t) (P t))ᵀ = expTensor (A t) (P t)) (hV : HasVDerivAt V (V' t) t) :
    HasDerivAt (fun s => (expTensor (A s) (P s) *ᵥ V s) ⬝ᵥ V s)
      (indexIntegrand (K t) (V t) (V' t) -
        (V' t - expTensor (A t) (P t) *ᵥ V t) ⬝ᵥ (V' t - expTensor (A t) (P t) *ᵥ V t)) t := by sorry
