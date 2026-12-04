-- Prove2me | Theorems.hex_86.hex_14.Thm_Formalism_L2_DIV_Cons_sgRec_fin
-- name    : Formalism.L2.DIV.Cons.sgRec_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:18:27.186639+00:00
-- url     : https://prove2.me/theorems/861491e7-a253-5ff2-a1dc-e23f3e974d9d
-- title:
--   Cons: sg Rec fin
-- statement:
--   The Cons construction uses the sg Rec fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/ShiftOfColTie.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/ShiftOfColTie.lean#L90-L98

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_c9.hex_85.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_ShiftOfColTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.L2.DIV Formalism.L2.Indef Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
variable {D : D7}

theorem Formalism.L2.DIV.Cons.sgRec_fin (L : SizeData₂ D) (u : D.what₂.Word) : (Function.support (shiftZ (sgRec L u))).Finite := by sorry
