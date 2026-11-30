-- Prove2me | Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
-- name    : UpperTheory.V.Fr.chRep_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:01.981451+00:00
-- url     : https://prove2.me/theorems/a85532f5-bb4a-553a-9c09-2746ee41f631
-- title:
--   Fr: ch Rep apply
-- statement:
--   The Fr construction uses the ch Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ContinuousCoboundaries2.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ContinuousCoboundaries2.lean#L106-L107

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_2d.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnitaryThreeReflectionRight
import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr

theorem UpperTheory.V.Fr.chRep_apply {k G : Type} [CommRing k] [Group G] (χ : G →* kˣ) (g : G) (x : k) :
    chRep χ g x = χ g * x := by sorry

attribute [defeq] UpperTheory.V.Fr.chRep_apply
