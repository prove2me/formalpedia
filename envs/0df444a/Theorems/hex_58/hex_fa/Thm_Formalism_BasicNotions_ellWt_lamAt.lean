-- Prove2me | Theorems.hex_58.hex_fa.Thm_Formalism_BasicNotions_ellWt_lamAt
-- name    : Formalism.BasicNotions.ellWt_lamAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:43:47.747744+00:00
-- url     : https://prove2.me/theorems/58faa90b-a5f2-429a-bdfb-fb118dc7f828
-- title:
--   Basic Notions: ell Wt lam At
-- statement:
--   The Basic Notions construction uses the ell Wt lam At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L230-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L230-L239

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
variable {D : D7}
variable {L : SizeData₂ D}

theorem Formalism.BasicNotions.ellWt_lamAt {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (s : Fin n') :
    ellWt (lamAt lam0 s) = ellWt (lam0 s) := by sorry
