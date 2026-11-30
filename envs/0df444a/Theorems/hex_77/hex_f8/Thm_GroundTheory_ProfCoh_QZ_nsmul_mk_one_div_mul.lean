-- Prove2me | Theorems.hex_77.hex_f8.Thm_GroundTheory_ProfCoh_QZ_nsmul_mk_one_div_mul
-- name    : GroundTheory.ProfCoh.QZ.nsmul_mk_one_div_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:35.75336+00:00
-- url     : https://prove2.me/theorems/77f8ee86-0c3e-592e-81af-842d6c752faa
-- title:
--   QZ: nsmul mk one div mul
-- statement:
--   The QZ construction uses the nsmul mk one div mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L27-L31

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
open GroundTheory.ProfCoh.QZ

theorem GroundTheory.ProfCoh.QZ.nsmul_mk_one_div_mul {a b : ℕ} (ha : a ≠ 0) : a • mk (1 / (a * b : ℕ)) = mk (1 / b) := by sorry
