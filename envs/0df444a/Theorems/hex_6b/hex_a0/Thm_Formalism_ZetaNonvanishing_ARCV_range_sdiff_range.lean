-- Prove2me | Theorems.hex_6b.hex_a0.Thm_Formalism_ZetaNonvanishing_ARCV_range_sdiff_range
-- name    : Formalism.ZetaNonvanishing.ARCV.range_sdiff_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:06:51.451984+00:00
-- url     : https://prove2.me/theorems/6ba0d988-2bf4-444e-8f83-c1331ef81cfd
-- title:
--   ARCV: range sdiff range
-- statement:
--   The ARCV construction uses the range sdiff range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/FactorialValuationBoundsProofFact.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/FactorialValuationBoundsProofFact.lean#L13-L16

import Mathlib
import Definitions.hex_80.hex_a1.Def_Formalism_FrobeniusContraction_HighestWeightResidueAvoids
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_cd.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_ContractBij
import Definitions.hex_ac.hex_70.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_FiniteCocyclesLeCocycles
import Definitions.hex_41.hex_3e.Def_Formalism_FrobeniusContraction_EulerC
import Definitions.hex_40.hex_2b.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LemmaS
import Definitions.hex_b7.hex_cd.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_FactorialValuationBoundsProofFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ARCV
open Polynomial

theorem Formalism.ZetaNonvanishing.ARCV.range_sdiff_range (H : ℕ) : Finset.range (2 * H) \ Finset.range H = Finset.Ico H (2 * H) := by sorry
