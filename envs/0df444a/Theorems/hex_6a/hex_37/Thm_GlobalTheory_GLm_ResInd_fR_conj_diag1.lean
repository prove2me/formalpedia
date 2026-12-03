-- Prove2me | Theorems.hex_6a.hex_37.Thm_GlobalTheory_GLm_ResInd_fR_conj_diag1
-- name    : GlobalTheory.GLm.ResInd.fR_conj_diag1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:27:46.840763+00:00
-- url     : https://prove2.me/theorems/6a3722a0-1130-4ed8-b76f-71d91ae04a2b
-- title:
--   Res Ind: f R conj diag1
-- statement:
--   The Res Ind construction uses the f R conj diag1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L546-L609
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L546-L609

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.ResInd.fR_conj_diag1 (ψ : AddChar (ZMod g) ℂ) (i k : ℕ) (hi : i ≤ k) (ρ : Gn g i → ℂ) (h : Gn g k)
    (y : Gn g (k + 1)) (hy : InMir (y : Mt g (k + 1))) :
    fR ψ i ρ (y⁻¹ * diag1 h (k + 1) * y) =
      fR ψ i ρ ((toG (tl k (y : Mt g (k + 1))))⁻¹ * h * toG (tl k (y : Mt g (k + 1)))) := by sorry
