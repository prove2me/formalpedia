-- Prove2me | Theorems.hex_9e.hex_43.Thm_GlobalTheory_Up_BallExPf_exists_unitary_diag
-- name    : GlobalTheory.Up.BallExPf.exists_unitary_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:53.89013+00:00
-- url     : https://prove2.me/theorems/9e432802-2f61-5407-afe9-ecc2e15dc558
-- title:
--   Ball Ex Pf: exists unitary diag
-- statement:
--   The Ball Ex Pf construction uses the exists unitary diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/OneAddLeLminorSq.lean#L15-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/OneAddLeLminorSq.lean#L15-L51

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_d7.hex_ae.Def_ReciprocityTheory_SemistableReduction_ShareBall
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddLeLminorSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.BallExPf
open Matrix ReciprocityTheory.MultiplicativeHeights
open scoped ComplexOrder MatrixOrder

theorem GlobalTheory.Up.BallExPf.exists_unitary_diag {r p : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.PosDef)
    (hJ : H * signMat p r * H = signMat p r) :
    ∃ g : Matrix (Fin r) (Fin r) ℂ, gᴴ * signMat p r * g = signMat p r ∧ gᴴ * H * g = 1 := by sorry
