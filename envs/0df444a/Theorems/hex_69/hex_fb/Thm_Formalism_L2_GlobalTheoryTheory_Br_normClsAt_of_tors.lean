-- Prove2me | Theorems.hex_69.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_Br_normClsAt_of_tors
-- name    : Formalism.L2.GlobalTheoryTheory.Br.normClsAt_of_tors
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:59:50.239385+00:00
-- url     : https://prove2.me/theorems/69fb9421-11c4-58ca-93c6-b1f17f3b21e7
-- title:
--   Br: norm Cls At of tors
-- statement:
--   The Br construction uses the norm Cls At of tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfTorsionCharacter.lean#L12-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfTorsionCharacter.lean#L12-L73

import Definitions.hex_bd.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitBZMap
import Definitions.hex_e9.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfTorsionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.Br.normClsAt_of_tors (hT : ChiTors) : NormClsAt := by sorry
