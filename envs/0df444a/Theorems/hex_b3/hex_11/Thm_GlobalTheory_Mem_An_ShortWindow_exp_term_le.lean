-- Prove2me | Theorems.hex_b3.hex_11.Thm_GlobalTheory_Mem_An_ShortWindow_exp_term_le
-- name    : GlobalTheory.Mem.An.ShortWindow.exp_term_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:26:53.264176+00:00
-- url     : https://prove2.me/theorems/b311808f-a360-5260-93c9-536be9bab1c4
-- title:
--   Short Window: exp term le
-- statement:
--   The Short Window construction uses the exp term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeNormOneShortInterval.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeNormOneShortInterval.lean#L30-L39

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeNormOneShortInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ShortWindow

theorem GlobalTheory.Mem.An.ShortWindow.exp_term_le {C x W y : ℝ} (hC : 0 < C) (hx : 0 < x) (hW : 1 ≤ W) (hWx : W ≤ x ^ (12 : ℝ))
    (hy : Real.log (200 * C) + 12 * Real.log x ≤ y) : C * Real.exp (-y) ≤ 1 / W / 200 := by sorry
