-- Prove2me | Theorems.hex_86.hex_65.Thm_GlobalTheory_TypeSum_CasBasis_smul_unitE_sub_mem_same
-- name    : GlobalTheory.TypeSum.CasBasis.smul_unitE_sub_mem_same
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:34.427438+00:00
-- url     : https://prove2.me/theorems/866501de-e066-55cb-81c9-0f5ebd804dde
-- title:
--   Cas Basis: smul unit E sub mem same
-- statement:
--   The Cas Basis construction uses the smul unit E sub mem same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebra.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebra.lean#L23-L29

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

theorem GlobalTheory.TypeSum.CasBasis.smul_unitE_sub_mem_same {a b : Fin n} (h : ε a = ε b) {c : ℂ} (hc : star c = c) :
    c • (unitE a b - unitE b a) ∈ lieSet ε := by sorry
