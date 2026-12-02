-- Prove2me | Theorems.hex_b1.hex_b7.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_exists_of_finset
-- name    : PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_of_finset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:06.267371+00:00
-- url     : https://prove2.me/theorems/b1b7c137-b7f2-5739-942d-64cd1a328749
-- title:
--   etale Colimit: exists of finset
-- statement:
--   The etale Colimit construction uses the exists of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L294-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHensA.lean#L294-L306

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

theorem PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_of_finset (s : Finset (etaleColimit R K)) :
    ∃ X : PointedEtale R K, ∀ y ∈ s, y ∈ Set.range (of X) := by sorry
