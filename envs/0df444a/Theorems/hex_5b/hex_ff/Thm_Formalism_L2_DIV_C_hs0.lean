-- Prove2me | Theorems.hex_5b.hex_ff.Thm_Formalism_L2_DIV_C_hs0
-- name    : Formalism.L2.DIV.C.hs0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:40:14.380442+00:00
-- url     : https://prove2.me/theorems/5bff35c6-0739-5c92-a3e1-838a9a7e7da2
-- title:
--   C: hs0
-- statement:
--   The C construction uses the hs0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/JetCountingProofs/SerAlongComp.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/JetCountingProofs/SerAlongComp.lean#L17-L18

import Definitions.hex_d3.hex_92.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_RelShape
import Definitions.hex_e7.hex_0c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_TwoPlaces
import Definitions.hex_93.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_SerAlongComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.C
open Formalism.DworkPowerSeriesWeights (Integral mvExp serAlong)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open MvPowerSeries
open Formalism.L2.Th1.D.BiextensionAlongSeries Formalism.L2.Th1.D.TwoPlaceCoordinateLemmas
variable {K : Type} [Field K]

theorem Formalism.L2.DIV.C.hs0 {α β : Type} [Finite α] {u : α → MvPowerSeries β K} (h : ∀ a, constantCoeff (u a) = 0) : HasSubst u := by sorry
