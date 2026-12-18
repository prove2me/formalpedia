-- Prove2me | Theorems.hex_4d.hex_f4.Thm_GlobalTheory_TwV_isPtAd_mul_lev
-- name    : GlobalTheory.TwV.isPtAd_mul_lev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:59:30.77659+00:00
-- url     : https://prove2.me/theorems/4df4bb58-61c5-5e94-a028-b3c9ed8f053a
-- title:
--   Tw V: is Pt Ad mul lev
-- statement:
--   The Tw V construction uses the is Pt Ad mul lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBasePointRightTranslateByChartLevel.lean#L48-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartBasePointRightTranslateByChartLevel.lean#L48-L72

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_a2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FunctionalConditionInvariantRightLevelTranslateStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartLevelBaseFrameCongrOneAtBadPrimeStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointFramesMoveIntegralRightTranslateStatement
import Definitions.hex_a4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBasePointRightTranslateByChartLevel
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwV.isPtAd_mul_lev : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ (i : ℕ) (hi : i ≤ D.R.m) (β : (St i hi).Ch) (x x' : UA D i hi) p (κ : ((St i hi).K β).lev.U), x'.1 = x.1 * κ.1 → IsPtAd A a i hi β x p → ∃ p', IsPtAd A a i hi β x' p') := by sorry
