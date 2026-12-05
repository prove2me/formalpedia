-- Prove2me | Theorems.hex_80.hex_17.Thm_GlobalTheory_SmoothCyclicApprox_contDiff_expProd_entry
-- name    : GlobalTheory.SmoothCyclicApprox.contDiff_expProd_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:59:29.156056+00:00
-- url     : https://prove2.me/theorems/8017accd-677f-571d-ad43-0b50b5e074d9
-- title:
--   Smooth Cyclic Approx: cont Diff exp Prod entry
-- statement:
--   The Smooth Cyclic Approx construction uses the cont Diff exp Prod entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothCycOfKFinSmooth.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmoothCycOfKFinSmooth.lean#L22-L24

import Mathlib
import Definitions.hex_36.hex_bc.Def_Formalism_PeriodIntegrals_LowCyc
import Definitions.hex_7f.hex_f6.Def_Formalism_PeriodIntegrals_KFinSmooth
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.SmoothCyclicApprox
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.SmoothCyclic
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.SmoothCyclicApprox.contDiff_expProd_entry {k : ℕ} (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    ContDiff ℝ ∞ fun t : Fin k → ℝ => (List.ofFn fun i => NormedSpace.exp (t i • Xs i)).prod a b := by sorry
