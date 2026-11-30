-- Prove2me | Theorems.hex_53.hex_ca.Thm_Formalism_BasicNotions_minkM_dvd_minkM
-- name    : Formalism.BasicNotions.minkM_dvd_minkM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:47.914262+00:00
-- url     : https://prove2.me/theorems/53ca905f-3504-5927-8288-484d3d261a9b
-- title:
--   Basic Notions: mink M dvd mink M
-- statement:
--   The Basic Notions construction uses the mink M dvd mink M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/MinkMEqMinkowskiNumber.lean#L74-L78

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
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

theorem Formalism.BasicNotions.minkM_dvd_minkM {n n' : ℕ} (h : n ≤ n') : minkM n ∣ minkM n' := by sorry
