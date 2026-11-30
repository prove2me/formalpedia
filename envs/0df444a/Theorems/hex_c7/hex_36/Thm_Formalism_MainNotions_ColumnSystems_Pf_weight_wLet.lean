-- Prove2me | Theorems.hex_c7.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_weight_wLet
-- name    : Formalism.MainNotions.ColumnSystems.Pf.weight_wLet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:56:02.180408+00:00
-- url     : https://prove2.me/theorems/c736edc6-03ea-5441-a969-4b93c8ee8d14
-- title:
--   Pf: weight w Let
-- statement:
--   The Pf construction uses the weight w Let property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/WeightWLet.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/WeightWLet.lean#L17-L28

import Definitions.hex_37.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockWh
import Definitions.hex_c5.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LogLeOfLeSq
import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.weight_wLet (X : Loc) (x : X.TT × Bool) (μ : (X.TT × Bool) × Fin (X.m + 1) →₀ ℕ) :
    Finsupp.weight (wLet X x) μ = multideg μ x := by sorry
