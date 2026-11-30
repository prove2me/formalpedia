-- Prove2me | Theorems.hex_73.hex_7b.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_fwd
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.nb_fwd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:56:20.276192+00:00
-- url     : https://prove2.me/theorems/737bd53d-91c1-5c59-abdc-13781e10de14
-- title:
--   NBk: nb fwd
-- statement:
--   The NBk construction uses the nb fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L360-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L360-L471

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
omit Bm S

theorem PI.UnitaryGroupMassFormula.DLm.NBk.nb_fwd {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (n : B.Mat k r) (hn : n ∈ C2.N0set k r z) :
    ∃ (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ),
      Bm *ᵥ zW k r z = 0 ∧ Sᴴ = -S ∧ n = unipotentBlockMatrix k r Bm S := by sorry
