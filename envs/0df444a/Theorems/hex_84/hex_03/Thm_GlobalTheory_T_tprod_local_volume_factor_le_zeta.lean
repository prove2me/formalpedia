-- Prove2me | Theorems.hex_84.hex_03.Thm_GlobalTheory_T_tprod_local_volume_factor_le_zeta
-- name    : GlobalTheory.T.tprod_local_volume_factor_le_zeta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:23.048613+00:00
-- url     : https://prove2.me/theorems/8403b806-6ac7-43e1-b044-63bc5e1d5fa5
-- title:
--   T: tprod local volume factor le zeta
-- statement:
--   The T construction uses the tprod local volume factor le zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodLocalVolumeFactorLeZetaStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodLocalVolumeFactorLeZetaStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodLocalVolumeFactorLeZeta
import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
import Definitions.hex_af.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorLowerBound
import Definitions.hex_74.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodLocalVolumeFactorLeZetaStatement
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

theorem GlobalTheory.T.tprod_local_volume_factor_le_zeta : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), 2 ≤ r → Multipliable (GlobalTheory.SUVol.locFactor E r) → ∏' v, GlobalTheory.SUVol.locFactor E r v ≤ (∏ i ∈ Finset.Icc 2 r, ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ i) ^ ReciprocityTheory.ChartRestriction.G.FD.fdeg E := by sorry
