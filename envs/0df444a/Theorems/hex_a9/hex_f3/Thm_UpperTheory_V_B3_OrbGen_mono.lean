-- Prove2me | Theorems.hex_a9.hex_f3.Thm_UpperTheory_V_B3_OrbGen_mono
-- name    : UpperTheory.V.B3.OrbGen.mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:40.666153+00:00
-- url     : https://prove2.me/theorems/a9f33792-c665-56ce-a410-03751935bd93
-- title:
--   Orb Gen: mono
-- statement:
--   The Orb Gen construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PlacesOfRationals/GenLeOfFintype.lean#L53-L65

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.B3
variable {Γ : Type} [Group Γ]
variable {C : Type} [CommGroup C]

theorem UpperTheory.V.B3.OrbGen.mono {ρ : Γ →* Monoid.End C} {A : Subgroup C} {g g' : ℕ} (h : OrbGen ρ A g) (hg : g ≤ g') :
    OrbGen ρ A g' := by sorry
