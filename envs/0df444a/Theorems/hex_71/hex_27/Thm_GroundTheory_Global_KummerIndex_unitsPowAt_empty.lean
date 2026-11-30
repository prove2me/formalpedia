-- Prove2me | Theorems.hex_71.hex_27.Thm_GroundTheory_Global_KummerIndex_unitsPowAt_empty
-- name    : GroundTheory.Global.KummerIndex.unitsPowAt_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:45:06.877186+00:00
-- url     : https://prove2.me/theorems/71277381-a2f9-5b1c-94a1-8d9bc2be3e2c
-- title:
--   Kummer Index: units Pow At empty
-- statement:
--   The Kummer Index construction uses the units Pow At empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean#L22-L24

import Mathlib
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_4f.hex_13.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.KummerIndex.unitsPowAt_empty (p : ℕ) : unitsPowAt (K := K) p ∅ = ⊤ := by sorry
