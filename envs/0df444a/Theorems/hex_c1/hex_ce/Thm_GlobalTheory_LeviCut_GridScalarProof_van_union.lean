-- Prove2me | Theorems.hex_c1.hex_ce.Thm_GlobalTheory_LeviCut_GridScalarProof_van_union
-- name    : GlobalTheory.LeviCut.GridScalarProof.van_union
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:36:05.331755+00:00
-- url     : https://prove2.me/theorems/c1ce0209-ec7c-573b-89f9-a6dd341d0597
-- title:
--   Grid Scalar Proof: van union
-- statement:
--   The Grid Scalar Proof construction uses the van union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L167-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L167-L180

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

theorem GlobalTheory.LeviCut.GridScalarProof.van_union {a b : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} (hD : Dom (a + b) e lam)
    {i s : ℕ} (hs1 : a ≤ s) (hs2 : s ≤ a + b) {U : Module.End ℚ V} (hU : U ∈ vanSub (a + b) e lam (Finset.Ico i a)) :
    U ∈ vanSub (a + b) e lam (Finset.Ico i a ∪ Finset.Ico s (a + b)) := by sorry
