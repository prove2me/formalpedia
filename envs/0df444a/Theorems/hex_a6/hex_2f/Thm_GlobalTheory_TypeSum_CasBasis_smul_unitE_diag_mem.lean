-- Prove2me | Theorems.hex_a6.hex_2f.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_diag_mem
-- name    : GlobalTheory.TypeSum.CasBasis.smul_unitE_diag_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:27.838705+00:00
-- url     : https://prove2.me/theorems/a62f1459-d728-58dd-b59d-0b4b24dbe6d1
-- title:
--   Cas Basis: smul unit E diag mem
-- statement:
--   The Cas Basis construction uses the smul unit E diag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebra.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebra.lean#L16-L21

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.TypeSum.CasBasis.smul_unitE_diag_mem (a : Fin n) {c : ℂ} (hc : star c = -c) : c • unitE a a ∈ lieSet ε := by sorry
