-- Prove2me | Theorems.hex_84.hex_06.Thm_GlobalTheory_GLm_ResInd_sum_conj_fR
-- name    : GlobalTheory.GLm.ResInd.sum_conj_fR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:39:46.779531+00:00
-- url     : https://prove2.me/theorems/84064ff5-3b29-4580-9bf9-64114ebcaf08
-- title:
--   Res Ind: sum conj f R
-- statement:
--   The Res Ind construction uses the sum conj f R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L159-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L159-L189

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

theorem GlobalTheory.GLm.ResInd.sum_conj_fR (ψ : AddChar (ZMod g) ℂ) (i n : ℕ) (hi : i ≤ n) (ρ : Gn g i → ℂ) (hρ : IsClass ρ)
    (z : Gn g n) :
    (∑ p : Gn g n, if InPar i (p : Mt g n) then fR ψ i ρ (p⁻¹ * z * p) else 0) =
      (g : ℂ) ^ (i * (n - i)) * Fintype.card (Gn g i) * if InPar i (z : Mt g n) then
        ρ (toG (tl i (z : Mt g n))) *
          ∑ w : Gn g (n - i), fU ψ (w⁻¹ * toG (br i (n - i) (z : Mt g n)) * w) else 0 := by sorry
