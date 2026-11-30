-- Prove2me | Theorems.hex_b6.hex_dd.Thm_UpperTheory_V_UnitaryThreeInertia_isPt_tor
-- name    : UpperTheory.V.UnitaryThreeInertia.isPt_tor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:12:17.838679+00:00
-- url     : https://prove2.me/theorems/b6dd207f-fb55-5fa2-a607-7bf68aba1e1f
-- title:
--   Unitary Three Inertia: is Pt tor
-- statement:
--   The Unitary Three Inertia construction uses the is Pt tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WeightedEntrySubMemIdeal.lean#L72-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WeightedEntrySubMemIdeal.lean#L72-L102

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_d7.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WeightedEntrySubMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.isPt_tor :
    ∀ {O : Type} [CommRing O] [IsLocalRing O] {G Γ ι : Type} [Group G] [Group Γ] [TopologicalSpace Γ] (F : Frame O G Γ ι) {R : Type} [CommRing R] [IsLocalRing R] [Algebra O R] (g₁ : Γ) (r : Γ →* GG 3 R) (t : Rˣ), F.IsPt g₁ r → F.IsPt g₁ (conjBy (tor R t) r) := by sorry
