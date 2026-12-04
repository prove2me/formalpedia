-- Prove2me | Theorems.hex_ba.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_family_form_holds
-- name    : Formalism.MainNotions.flipOneThree.Pf.theorem_I_family_form_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:11:39.249347+00:00
-- url     : https://prove2.me/theorems/bad42390-76d3-57df-9d92-568e98b4638a
-- title:
--   Pf: theorem I family form holds
-- statement:
--   The Pf construction uses the theorem I family form holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor.lean#L21-L45

import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_47.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TauP
import Definitions.hex_f3.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.theorem_I_family_form_holds {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : SecondPartFamilyClosed Fm := by sorry
