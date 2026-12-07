-- Prove2me | Theorems.hex_a1.hex_4a.Thm_GlobalTheory_FibreVanish_gdet_dilN
-- name    : GlobalTheory.FibreVanish.gdet_dilN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:14:49.152801+00:00
-- url     : https://prove2.me/theorems/a14a6d55-6047-5d24-8915-95a0d107f54a
-- title:
--   Fibre Vanish: gdet dil N
-- statement:
--   The Fibre Vanish construction uses the gdet dil N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearFullRankVanishes.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearFullRankVanishes.lean#L77-L83

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_dd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddHaarMatrixSpace
import Definitions.hex_3c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantFormZeroStatement
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjectionStatement
import Definitions.hex_64.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureAdditiveAutomorphismScaleStatement
import Definitions.hex_0b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankExtensionIntegralExistsStatement
import Definitions.hex_3d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearFullRankVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreVanish
open GlobalTheory.SplitFlip Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FibreVanish.gdet_dilN (ρ e : ℕ) (t : kˣ) : gdet (dilN ρ e t) = t ^ e := by sorry
