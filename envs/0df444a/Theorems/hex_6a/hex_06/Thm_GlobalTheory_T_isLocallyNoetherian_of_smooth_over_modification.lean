-- Prove2me | Theorems.hex_6a.hex_06.Thm_GlobalTheory_T_isLocallyNoetherian_of_smooth_over_modification
-- name    : GlobalTheory.T.isLocallyNoetherian_of_smooth_over_modification
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:40.303049+00:00
-- url     : https://prove2.me/theorems/6a06a4bf-b1be-5e27-bcb0-83c223b262b2
-- title:
--   T: is Locally Noetherian of smooth over modification
-- statement:
--   The T construction uses the is Locally Noetherian of smooth over modification property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianOfSmoothOverModificationStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianOfSmoothOverModificationStatement.lean#L11-L12

import Mathlib
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfSmoothOverModification
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfSmoothOverModificationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLocallyNoetherian_of_smooth_over_modification : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (M : Modif R) (G : Over M.S), Smooth G.hom → IsLocallyNoetherian G.left := by sorry
