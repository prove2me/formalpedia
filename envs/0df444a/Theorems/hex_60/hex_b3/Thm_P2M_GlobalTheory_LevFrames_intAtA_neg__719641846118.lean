-- Prove2me | Theorems.hex_60.hex_b3.Thm_P2M_GlobalTheory_LevFrames_intAtA_neg__719641846118
-- name    : P2M_GlobalTheory_LevFrames_intAtA_neg__719641846118
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:35.782293+00:00
-- url     : https://prove2.me/theorems/60b3a1bc-f7c2-5456-8040-cb8cf3e39981
-- title:
--   P2 M Global Theory Lev Frames int At A neg  719641846118: P2 M Global Theory Lev Frames int At A neg  719641846118
-- statement:
--   The P2 M Global Theory Lev Frames int At A neg  719641846118 construction uses the P2 M Global Theory Lev Frames int At A neg  719641846118 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FramesOfRightTranslatePointPrincipalCongruence.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FramesOfRightTranslatePointPrincipalCongruence.lean#L23-L26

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

theorem P2M_GlobalTheory_LevFrames_intAtA_neg__719641846118 (P : HeightOneSpectrum (𝓞 E)) {a : E ⊗[F] FiniteAdeleRing (𝓞 F) F} (h : IntAtA (F := F) P a) :
    IntAtA (F := F) P (-a) := by sorry

alias «GlobalTheory».«LevFrames».«intAtA_neg'» := P2M_GlobalTheory_LevFrames_intAtA_neg__719641846118
