-- Prove2me | Theorems.hex_84.hex_ea.Thm_GlobalTheory_OddHalfProduct_qf_shift
-- name    : GlobalTheory.OddHalfProduct.qf_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:27:04.577627+00:00
-- url     : https://prove2.me/theorems/84ea5673-cbb9-44cd-a893-9d741630b552
-- title:
--   Odd Half Product: qf shift
-- statement:
--   The Odd Half Product construction uses the qf shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeierstrassPOddMulSubTwoTorsionProduct.lean#L28-L34

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.OddHalfProduct
open Formalism.L2.Th1.F

theorem GlobalTheory.OddHalfProduct.qf_shift (L : PeriodPair) (y z ω : ℂ) :
    qf L (y + z) ω = qf L y ω * Complex.exp ((Real.pi : ℂ) * herm L z ω) := by sorry
