-- Prove2me | Theorems.hex_5e.hex_54.Thm_UpperTheory_V_Loc_contAction_chRep
-- name    : UpperTheory.V.Loc.contAction_chRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:17:09.702193+00:00
-- url     : https://prove2.me/theorems/5e542545-fd2d-58d5-9cee-96e0c7a19833
-- title:
--   Loc: cont Action ch Rep
-- statement:
--   The Loc construction uses the cont Action ch Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L137-L138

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

theorem UpperTheory.V.Loc.contAction_chRep {a : G →* Bˣ} (ha : Continuous fun g => (a g : B)) : ContAction (chRep a) := by sorry
