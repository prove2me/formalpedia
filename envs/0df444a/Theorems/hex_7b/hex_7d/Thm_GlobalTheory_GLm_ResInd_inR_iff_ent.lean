-- Prove2me | Theorems.hex_7b.hex_7d.Thm_GlobalTheory_GLm_ResInd_inR_iff_ent
-- name    : GlobalTheory.GLm.ResInd.inR_iff_ent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:37:41.495181+00:00
-- url     : https://prove2.me/theorems/7b7d5820-c9a8-5875-98a5-2ab15ad0ac04
-- title:
--   Res Ind: in R iff ent
-- statement:
--   The Res Ind construction uses the in R iff ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L416-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L416-L443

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

theorem GlobalTheory.GLm.ResInd.inR_iff_ent {i n : ℕ} (M : Mt g n) :
    InR i M ↔ (∀ a b : ℕ, b < i → i ≤ a → entN M a b = 0) ∧
      ∀ a b : ℕ, i ≤ b → a < n → (b < a → entN M a b = 0) ∧ (a = b → entN M a b = 1) := by sorry
