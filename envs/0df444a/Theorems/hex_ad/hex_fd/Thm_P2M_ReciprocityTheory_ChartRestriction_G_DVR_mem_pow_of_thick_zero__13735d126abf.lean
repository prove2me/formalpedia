-- Prove2me | Theorems.hex_ad.hex_fd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_mem_pow_of_thick_zero__13735d126abf
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_mem_pow_of_thick_zero__13735d126abf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:17.732041+00:00
-- url     : https://prove2.me/theorems/adfd6c79-ee58-54a1-b05c-5819a11fcf17
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR mem pow of thick zero  13735d126abf: P2 M Reciprocity Theory Chart Restriction G DVR mem pow of thick zero  13735d126abf
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR mem pow of thick zero  13735d126abf construction uses the P2 M Reciprocity Theory Chart Restriction G DVR mem pow of thick zero  13735d126abf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/MemPowOfThickZero.lean#L13-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/MemPowOfThickZero.lean#L13-L47

import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_6c.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemPowOfThickZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_mem_pow_of_thick_zero__13735d126abf (G : Over (Spec (CommRingCat.of V))) [Flat G.hom] (ϖ : V) (hϖ : Irreducible ϖ)
    (U : G.left.Opens) (x : Γ(G.left, U)) (e : ℕ)
    (hx : ((fstG (maximalIdeal V) e G).left.app U).hom x = 0) :
    x ∈ Ideal.span {(G.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
      ((G.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom ϖ))} ^ (e + 1) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«mem_pow_of_thick_zero'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_mem_pow_of_thick_zero__13735d126abf
