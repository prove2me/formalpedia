-- Prove2me | Theorems.hex_a7.hex_9f.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_algebraMap_eq_of_base
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.algebraMap_eq_of_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:37.833152+00:00
-- url     : https://prove2.me/theorems/a79f8883-1d6d-5a2f-a1ac-8ae86af132c2
-- title:
--   etale Colimit: algebra Map eq of base
-- statement:
--   The etale Colimit construction uses the algebra Map eq of base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L322-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L322-L322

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

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.algebraMap_eq_of_base : algebraMap R (etaleColimit R K) = of base := by sorry
