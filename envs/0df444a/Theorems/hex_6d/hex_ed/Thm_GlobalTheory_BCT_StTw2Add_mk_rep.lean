-- Prove2me | Theorems.hex_6d.hex_ed.Thm_GlobalTheory_BCT_StTw2Add_mk_rep
-- name    : GlobalTheory.BCT.StTw2Add.mk_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:23.810854+00:00
-- url     : https://prove2.me/theorems/6dedd11c-3fac-5811-82e3-d029482c3fa4
-- title:
--   St Tw2 Add: mk rep
-- statement:
--   The St Tw2 Add construction uses the mk rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyNrmLTwConj.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyNrmLTwConj.lean#L30-L30

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep
import Theorems.hex_85.hex_92.Thm_GlobalTheory_BCT_ClsFin_mk_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTw2Add
variable {G : Type} [Group G]

theorem GlobalTheory.BCT.StTw2Add.mk_rep (θ : G →* G) (c : TwCl θ) : (Quot.mk _ c.rep : TwCl θ) = c := by sorry
