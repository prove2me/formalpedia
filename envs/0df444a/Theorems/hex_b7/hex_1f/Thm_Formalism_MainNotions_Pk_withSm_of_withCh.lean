-- Prove2me | Theorems.hex_b7.hex_1f.Thm_Formalism_MainNotions_Pk_withSm_of_withCh
-- name    : Formalism.MainNotions.Pk.withSm_of_withCh
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:26.918033+00:00
-- url     : https://prove2.me/theorems/b71fd3ed-acda-57b6-9bea-71baec5121cc
-- title:
--   Pk: with Sm of with Ch
-- statement:
--   The Pk construction uses the with Sm of with Ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/WithSmOfWithCh.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/WithSmOfWithCh.lean#L22-L23

import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_fa.hex_c9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DGamMink
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions

theorem Formalism.MainNotions.Pk.withSm_of_withCh {𝒞 : FamClass} {eps : ℝ} (Fm : FamP eps) (h : WithCh 𝒞 Fm) : WithSm (WithCh 𝒞) Fm := by sorry
