-- Prove2me | Theorems.hex_85.hex_4f.Thm_UpperTheory_V_Loc_colRep_apply
-- name    : UpperTheory.V.Loc.colRep_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:26.140315+00:00
-- url     : https://prove2.me/theorems/854fc365-15a0-5100-a1b9-69b4e8c861d5
-- title:
--   Loc: col Rep apply
-- statement:
--   The Loc construction uses the col Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L51-L52

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]

theorem UpperTheory.V.Loc.colRep_apply {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n B) (g : G) (v : n → B) :
    colRep r g v = (r g : Matrix n n B).mulVec v := by sorry
