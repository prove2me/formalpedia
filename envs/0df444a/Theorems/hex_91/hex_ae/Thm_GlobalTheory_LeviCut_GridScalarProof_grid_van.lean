-- Prove2me | Theorems.hex_91.hex_ae.Thm_GlobalTheory_LeviCut_GridScalarProof_grid_van
-- name    : GlobalTheory.LeviCut.GridScalarProof.grid_van
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:16.860107+00:00
-- url     : https://prove2.me/theorems/91ae144b-92bf-56a2-a79a-c63cf2d84159
-- title:
--   Grid Scalar Proof: grid van
-- statement:
--   The Grid Scalar Proof construction uses the grid van property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L220-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L220-L232

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.GridScalarProof.grid_van {a b K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} (he : GlRel (a + b) e)
    (hD : Dom (a + b) e lam) {T : Module.End ℚ V} (hT : T ∈ vanSub (a + b) e lam (Finset.range a)) :
    ∀ t i, t ≤ i → i ≤ a → gridP (fun c d => adj (e c d)) K a b t T ∈ vanSub (a + b) e lam (Finset.Ico i a) := by sorry
