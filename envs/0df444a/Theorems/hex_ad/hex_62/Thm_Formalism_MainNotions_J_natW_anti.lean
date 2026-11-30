-- Prove2me | Theorems.hex_ad.hex_62.Thm_Formalism_MainNotions_J_natW_anti
-- name    : Formalism.MainNotions.J.natW_anti
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:11.481059+00:00
-- url     : https://prove2.me/theorems/ad628dc3-aefe-572f-bfdf-5c1ec9167da9
-- title:
--   J: nat W anti
-- statement:
--   The J construction uses the nat W anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLd.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLd.lean#L30-L34

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant

theorem Formalism.MainNotions.J.natW_anti {N : ℕ} (lam : DomWeight N) : Antitone lam.natW := by sorry
