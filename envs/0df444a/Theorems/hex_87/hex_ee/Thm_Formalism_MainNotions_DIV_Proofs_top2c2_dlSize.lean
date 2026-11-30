-- Prove2me | Theorems.hex_87.hex_ee.Thm_Formalism_MainNotions_DIV_Proofs_top2c2_dlSize
-- name    : Formalism.MainNotions.DIV.Proofs.top2c2_dlSize
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:32:57.888128+00:00
-- url     : https://prove2.me/theorems/87ee3184-3da9-5a05-8fce-a8a120e724a8
-- title:
--   Proofs: top2c2 dl Size
-- statement:
--   The Proofs construction uses the top2c2 dl Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/UniformSizeBoundOfOpenFamily.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/UniformSizeBoundOfOpenFamily.lean#L27-L33

import Mathlib
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_3d.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_UniformSizeBoundOfOpenFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Proofs.top2c2_dlSize (eps : ℝ) (Fm : FamP eps) : J.DlSize Fm := by sorry
