-- Prove2me | Theorems.hex_52.hex_be.Thm_GlobalTheory_T_inv_smul_mem_rationalHomLatticeScaled_of_normScale
-- name    : GlobalTheory.T.inv_smul_mem_rationalHomLatticeScaled_of_normScale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:54:40.538437+00:00
-- url     : https://prove2.me/theorems/52be7df7-ea25-5ea5-878d-aa070ba15354
-- title:
--   T: inv smul mem rational Hom Lattice Scaled of norm Scale
-- statement:
--   The T construction uses the inv smul mem rational Hom Lattice Scaled of norm Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvSmulMemRationalHomLatticeScaledOfNormScaleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvSmulMemRationalHomLatticeScaledOfNormScaleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvSmulMemRationalHomLatticeScaledOfNormScale
import Mathlib
import Definitions.hex_bd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLsB
import Definitions.hex_7c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvSmulMemRationalHomLatticeScaledOfNormScaleStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inv_smul_mem_rationalHomLatticeScaled_of_normScale : ∀ (D : Formalism.BasicNotions.D7) (cc : Ideal (𝓞 D.host.K)) (r : D.host.E) (a d : ℕ), cc ≠ ⊥ → GlobalTheory.NormExact.IsScale D cc r → ∀ z ∈ GlobalTheory.InertSign.RL D cc (Formalism.MainNotions.StandardLatticesGL3.stdL D a) (Formalism.MainNotions.StandardLatticesGL3.stdL D d), r⁻¹ • z ∈ GlobalTheory.InertSign.RL D D.host.ccK (GlobalTheory.VacRead.lsB D cc r a) (Formalism.MainNotions.StandardLatticesGL3.stdL D d) := by sorry
