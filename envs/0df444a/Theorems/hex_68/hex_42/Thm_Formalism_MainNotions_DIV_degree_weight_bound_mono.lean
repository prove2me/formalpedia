-- Prove2me | Theorems.hex_68.hex_42.Thm_Formalism_MainNotions_DIV_degree_weight_bound_mono
-- name    : Formalism.MainNotions.DIV.degree_weight_bound_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:24:26.934044+00:00
-- url     : https://prove2.me/theorems/6842e200-8998-4501-9912-21c6ecfcfbe8
-- title:
--   DIV: degree weight bound mono
-- statement:
--   The DIV construction uses the degree weight bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/DivisionAdmissibleFamilyOfData.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/DivisionAdmissibleFamilyOfData.lean#L44-L46

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.DIV.degree_weight_bound_mono {C C' : ℝ} (hC : C ≤ C') (h : LocalQuadraticParts.adm11 D L C) : LocalQuadraticParts.adm11 D L C' := by sorry
