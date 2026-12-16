-- Prove2me | Theorems.hex_a8.hex_0d.Thm_GlobalTheory_T_intBilinFormToReal_mem_psdCone_of_pos
-- name    : GlobalTheory.T.intBilinFormToReal_mem_psdCone_of_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:16:33.730761+00:00
-- url     : https://prove2.me/theorems/a80d17df-c5c9-51ff-b81d-d83c5cbd7bff
-- title:
--   T: int Bilin Form To Real mem psd Cone of pos
-- statement:
--   The T construction uses the int Bilin Form To Real mem psd Cone of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntBilinFormToRealMemPsdConeOfPosStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntBilinFormToRealMemPsdConeOfPosStatement.lean#L6-L7

import Mathlib
import Definitions.hex_14.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntBilinFormToRealMemPsdConeOfPos
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_fa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntBilinFormToRealMemPsdConeOfPosStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.intBilinFormToReal_mem_psdCone_of_pos : ∀ (r : ℕ) (b : LinearMap.BilinForm ℤ (Fin r → ℤ)), (∀ x y, b x y = b y x) → (∀ x, x ≠ 0 → 0 < b x x) → toReal b ∈ psdCone (id : ℤ → ℤ) (Fin r → ℤ) := by sorry
