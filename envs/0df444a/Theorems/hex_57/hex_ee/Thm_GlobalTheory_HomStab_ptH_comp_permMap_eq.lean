-- Prove2me | Theorems.hex_57.hex_ee.Thm_GlobalTheory_HomStab_ptH_comp_permMap_eq
-- name    : GlobalTheory.HomStab.ptH_comp_permMap_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:39.355499+00:00
-- url     : https://prove2.me/theorems/57ee3dcc-dde1-54b6-9dfe-0e8dc9398daa
-- title:
--   Hom Stab: pt H comp perm Map eq
-- statement:
--   The Hom Stab construction uses the pt H comp perm Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PtHCompPermMapOfEquivariant.lean#L9-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PtHCompPermMapOfEquivariant.lean#L9-L45

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_31.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyMapEqOfInnerConj
import Definitions.hex_9c.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PtHCompPermMapOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab

theorem GlobalTheory.HomStab.ptH_comp_permMap_eq : ∀ (k G H H' X Y : Type) [CommRing k] [Group G] [Group H] [Group H'] [MulAction G X] [MulAction G Y] (φ : H →* G) (φ' : H' →* G) (σ : H' →* H) (x : X) (hx : ∀ h, φ' h • x = x) (y : Y) (hy : ∀ h, φ h • y = y) (f : X → Y) (hf : ∀ (g : G) z, f (g • z) = g • f z) (g : G), φ.comp σ = φ' → g • f x = y → (∀ h, g * φ' h = φ' h * g) → ∀ n : ℕ, ptH k φ' x hx n ≫ hMap (permMap f hf (Rep.trivial k G k)) n = groupHomology.map (A := Rep.trivial k H' k) (B := Rep.trivial k H k) σ (𝟙 (Rep.trivial k H' k)) n ≫ ptH k φ y hy n := by sorry
