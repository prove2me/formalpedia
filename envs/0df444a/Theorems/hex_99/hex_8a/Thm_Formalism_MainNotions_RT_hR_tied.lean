-- Prove2me | Theorems.hex_99.hex_8a.Thm_Formalism_MainNotions_RT_hR_tied
-- name    : Formalism.MainNotions.RT.hR_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:50.638559+00:00
-- url     : https://prove2.me/theorems/998accb8-8fcb-5d92-a63c-2922b5d1c80d
-- title:
--   RT: h R tied
-- statement:
--   The RT construction uses the h R tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegralityOfRationalityLocal.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegralityOfRationalityLocal.lean#L82-L88

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.GlobalTheoryTheory
variable (D : D7) (u : D.what₂.Word)
variable {D u}
variable {eps : ℝ}

theorem Formalism.MainNotions.RT.hR_tied (Fm : FamP eps) (tie : FamU Fm fun D u => FormsTwistCompatibilityFamily D u ∧ admS D u)
    (hF : ∀ (D : D7) (u : D.what₂.Word), FiSt0T D u) (hX : ∀ (D : D7) (u : D.what₂.Word), CrossDia0T D u)
    (hU : ∀ (D : D7) (u : D.what₂.Word), UnfAll0T D u) : FamU Fm LocalLatticeBases.HeckeRamifiedLevelZero := by sorry
