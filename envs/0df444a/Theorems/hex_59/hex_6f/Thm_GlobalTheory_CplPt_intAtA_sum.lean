-- Prove2me | Theorems.hex_59.hex_6f.Thm_GlobalTheory_CplPt_intAtA_sum
-- name    : GlobalTheory.CplPt.intAtA_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:08:45.265885+00:00
-- url     : https://prove2.me/theorems/596f7ddd-4414-5766-bd61-f37866ba0c5e
-- title:
--   Cpl Pt: int At A sum
-- statement:
--   The Cpl Pt construction uses the int At A sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointRightTranslateByLevelCoupledStep.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointRightTranslateByLevelCoupledStep.lean#L49-L56

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open GlobalTheory.TopStep Formalism.L2.Forms Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.CplPt
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.CplPt.intAtA_sum {ι : Type} (s : Finset ι) (f : ι → E ⊗[F] FiniteAdeleRing (𝓞 F) F) (h : ∀ i ∈ s, IntAtA (F := F) P (f i)) :
    IntAtA (F := F) P (∑ i ∈ s, f i) := by sorry
