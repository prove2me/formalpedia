-- Prove2me | Theorems.hex_c3.hex_39.Thm_P2M_GlobalTheory_LevFrames_intAtA_pow__9c6420366cc1
-- name    : P2M_GlobalTheory_LevFrames_intAtA_pow__9c6420366cc1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:17:34.246077+00:00
-- url     : https://prove2.me/theorems/c339ba1b-22b0-5bbd-97d9-48ba5501eb47
-- title:
--   P2 M Global Theory Lev Frames int At A pow  9c6420366cc1: P2 M Global Theory Lev Frames int At A pow  9c6420366cc1
-- statement:
--   The P2 M Global Theory Lev Frames int At A pow  9c6420366cc1 construction uses the P2 M Global Theory Lev Frames int At A pow  9c6420366cc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FramesOfRightTranslatePointPrincipalCongruence.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FramesOfRightTranslatePointPrincipalCongruence.lean#L28-L32

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_d6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramesOfRightTranslatePointPrincipalCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.LevFrames
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}

theorem P2M_GlobalTheory_LevFrames_intAtA_pow__9c6420366cc1 (P : HeightOneSpectrum (𝓞 E)) {a : E ⊗[F] FiniteAdeleRing (𝓞 F) F} (h : IntAtA (F := F) P a) (m : ℕ) :
    IntAtA (F := F) P (a ^ m) := by sorry

alias «GlobalTheory».«LevFrames».«intAtA_pow'» := P2M_GlobalTheory_LevFrames_intAtA_pow__9c6420366cc1
