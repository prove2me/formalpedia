-- Prove2me | Theorems.hex_4c.hex_dd.Thm_UpperTheory_V_Loc_contAction_twist
-- name    : UpperTheory.V.Loc.contAction_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:01.222575+00:00
-- url     : https://prove2.me/theorems/4cdd3fec-b7f9-5d61-bad4-ecc1a2ea7092
-- title:
--   Loc: cont Action twist
-- statement:
--   The Loc construction uses the cont Action twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L140-L143

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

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

theorem UpperTheory.V.Loc.contAction_twist {V : Type} [AddCommGroup V] [Module B V] [TopologicalSpace V] [ContinuousSMul B V]
    {a : G →* Bˣ} (ha : Continuous fun g => (a g : B)) {ρ : Representation B G V} (hρ : ContAction ρ) :
    ContAction (twist a ρ) := by sorry
