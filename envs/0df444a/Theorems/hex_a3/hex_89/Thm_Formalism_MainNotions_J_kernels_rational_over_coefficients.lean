-- Prove2me | Theorems.hex_a3.hex_89.Thm_Formalism_MainNotions_J_kernels_rational_over_coefficients
-- name    : Formalism.MainNotions.J.kernels_rational_over_coefficients
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:12.597249+00:00
-- url     : https://prove2.me/theorems/a3891800-f546-56fe-88ba-fe2f746d6e2f
-- title:
--   J: kernels rational over coefficients
-- statement:
--   The J construction uses the kernels rational over coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLw.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLw.lean#L12-L15

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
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
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.kernels_rational_over_coefficients (D : D7) (hK : StandardLatticesGL3.kRat D) (h6 : ∀ u, product_first_zeroth_parts.Conclusion6 D u) : LocalQuadraticParts.KernelRationality D := by sorry
