-- Prove2me | Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
-- name    : Formalism.BasicNotions.DGamMink.smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:51:36.48593+00:00
-- url     : https://prove2.me/theorems/991137ce-fa44-4b60-ad2f-2d701d704cc7
-- title:
--   DGam Mink: smooth
-- statement:
--   The DGam Mink construction uses the smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L117-L119

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)

theorem Formalism.BasicNotions.DGamMink.smooth {D : D7} (h : DGamMink D) (hD : DGamDef D) (u : D.what₂.Word) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ (D.mem u).C.DGam) : p ≤ 2 * D.R.f * D.R.N D.R.m + 1 := by sorry
