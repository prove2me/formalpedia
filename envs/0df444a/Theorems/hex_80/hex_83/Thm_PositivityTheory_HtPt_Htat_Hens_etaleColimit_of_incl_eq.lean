-- Prove2me | Theorems.hex_80.hex_83.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_of_incl_eq
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.of_incl_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:09.184444+00:00
-- url     : https://prove2.me/theorems/80832c38-0dd0-5f81-97f9-552090e7d7f3
-- title:
--   etale Colimit: of incl eq
-- statement:
--   The etale Colimit construction uses the of incl eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L413-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L413-L420

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.of_incl_eq (j : Std R K) (a : (incl R K).obj j) :
    of ((incl R K).obj j) a = (colimit.ι (incl R K ⋙ diagram R K) j).hom a := by sorry
