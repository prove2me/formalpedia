-- Prove2me | Theorems.hex_9b.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_Br_iXm_leftInv
-- name    : Formalism.L2.GlobalTheoryTheory.Br.iXm_leftInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:53:05.557882+00:00
-- url     : https://prove2.me/theorems/9b8d91a7-1eed-5682-92ed-8b5f27ffc864
-- title:
--   Br: i Xm left Inv
-- statement:
--   The Br construction uses the i Xm left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExistsOnOfPosDef.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ExistsOnOfPosDef.lean#L68-L71

import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
open scoped ComplexOrder
variable {D : D7}
variable (D)

theorem Formalism.L2.GlobalTheoryTheory.Br.iXm_leftInv : ∃ L : Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m)) D.host.E, L * iXm D = 1 := by sorry
