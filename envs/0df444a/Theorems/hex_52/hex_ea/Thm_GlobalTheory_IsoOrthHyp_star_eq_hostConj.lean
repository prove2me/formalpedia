-- Prove2me | Theorems.hex_52.hex_ea.Thm_GlobalTheory_IsoOrthHyp_star_eq_hostConj
-- name    : GlobalTheory.IsoOrthHyp.star_eq_hostConj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:37:56.227285+00:00
-- url     : https://prove2.me/theorems/52eae3d4-1bc0-4469-a87b-b62d49bcd3be
-- title:
--   Iso Orth Hyp: star eq host Conj
-- statement:
--   The Iso Orth Hyp construction uses the star eq host Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsotropicOrthHyp.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsotropicOrthHyp.lean#L38-L45

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_dd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsotropicOrthHyp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoOrthHyp
open Matrix

theorem GlobalTheory.IsoOrthHyp.star_eq_hostConj (D : D7) (x : D.host.E) : starRingEnd D.host.E x = D.host.conj x := by sorry
