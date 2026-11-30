-- Prove2me | Theorems.hex_d1.hex_9f.Thm_UpperTheory_V_UnitaryThreeInertia_existsUnique_isPtHom
-- name    : UpperTheory.V.UnitaryThreeInertia.existsUnique_isPtHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:12:28.80281+00:00
-- url     : https://prove2.me/theorems/d19f21ae-55f1-5087-808b-e98abebfeb34
-- title:
--   Unitary Three Inertia: exists Unique is Pt Hom
-- statement:
--   The Unitary Three Inertia construction uses the exists Unique is Pt Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsUniqueIsPtHom.lean#L46-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsUniqueIsPtHom.lean#L46-L108

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_2a.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsUniqueIsPtHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.existsUnique_isPtHom :
    ∀ {O R Γ K : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [Group Γ] [CommRing K] [Algebra O K] (u : Γ →* GG 3 R) (ξ : Sring O u →ₐ[O] K), ∃! r, IsPtHom u ξ r := by sorry
