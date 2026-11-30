-- Prove2me | Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:35:21.256031+00:00
-- url     : https://prove2.me/theorems/8fd59cb1-e582-5f6c-9a9d-1681a3d3c25e
-- title:
--   Pf: Tt Lin F apply
-- statement:
--   The Pf construction uses the Tt Lin F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FormValuationGeNegDegree.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FormValuationGeNegDegree.lean#L48-L48

import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
import Definitions.hex_1d.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FormValuationGeNegDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply (X : Sys p) (v : X.Pl) (i J : ℕ) (F : X.Fm J) : TtLinF X v i J F = X.Tt v i J F := by sorry

attribute [defeq] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
