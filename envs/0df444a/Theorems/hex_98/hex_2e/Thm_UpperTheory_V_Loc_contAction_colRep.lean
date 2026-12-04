-- Prove2me | Theorems.hex_98.hex_2e.Thm_UpperTheory_V_Loc_contAction_colRep
-- name    : UpperTheory.V.Loc.contAction_colRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:14:31.538862+00:00
-- url     : https://prove2.me/theorems/982ee260-dc64-5b8e-aa68-3a91abbedda5
-- title:
--   Loc: cont Action col Rep
-- statement:
--   The Loc construction uses the cont Action col Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L155-L157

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
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

theorem UpperTheory.V.Loc.contAction_colRep {n : Type} [Fintype n] [DecidableEq n] {r : G →* GL n B}
    (hr : Continuous fun g => (r g : Matrix n n B)) : ContAction (colRep r) := by sorry
