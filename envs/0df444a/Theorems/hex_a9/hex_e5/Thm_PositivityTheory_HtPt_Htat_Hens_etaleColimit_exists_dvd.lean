-- Prove2me | Theorems.hex_a9.hex_e5.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_dvd
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:39:39.084354+00:00
-- url     : https://prove2.me/theorems/a9e5f2ef-8eb2-5888-8d0a-9a59524803ce
-- title:
--   etale Colimit: exists dvd
-- statement:
--   The etale Colimit construction uses the exists dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHens.lean#L122-L130

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Polynomial IsLocalRing TensorProduct
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
open PointedEtale
variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
variable [IsDomain R]
variable [IsIntegrallyClosed R]

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_dvd {a : etaleColimit R K} (ha : a ≠ 0) : ∃ (b : etaleColimit R K) (r : R), r ≠ 0 ∧
    a * b = algebraMap R _ r := by sorry
