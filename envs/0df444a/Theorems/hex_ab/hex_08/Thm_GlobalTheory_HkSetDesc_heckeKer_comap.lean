-- Prove2me | Theorems.hex_ab.hex_08.Thm_GlobalTheory_HkSetDesc_heckeKer_comap
-- name    : GlobalTheory.HkSetDesc.heckeKer_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:37:22.900649+00:00
-- url     : https://prove2.me/theorems/ab089931-6f2f-4c0e-bab8-541c96f68cc3
-- title:
--   Hk Set Desc: hecke Ker comap
-- statement:
--   The Hk Set Desc construction uses the hecke Ker comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeSetDescends.lean#L126-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeSetDescends.lean#L126-L182

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeOfIsPullback
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeSetDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkSetDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {S : Scheme.{0}}

theorem GlobalTheory.HkSetDesc.heckeKer_comap (D : Datum H) (P : Ideal (𝓞 E)) (p i : ℕ) (t : SAB H S) {T T' : Over S} (e : T' ⟶ T)
    (r : (T ⟶ t.G) →* (T' ⟶ t.G)) (he : ∀ x, r x = e ≫ x) (hp : (p : 𝓞 E) ∈ P)
    (hr : Function.Injective r) (hs : ∀ y, y ^ (p ^ 2) = 1 → ∃ x, r x = y)
    (hw : ∀ x y, x ^ (p ^ 2) = 1 → y ^ (p ^ 2) = 1 → Out.WeilIs t.G t.PP.L ((p : ℤ) ^ 2) (r x) (r y) 1 →
      Out.WeilIs t.G t.PP.L ((p : ℤ) ^ 2) x y 1)
    (C : Subgroup (T' ⟶ t.G)) (hC : t.HeckeKer T' D P p i C) : t.HeckeKer T D P p i (C.comap r) := by sorry
