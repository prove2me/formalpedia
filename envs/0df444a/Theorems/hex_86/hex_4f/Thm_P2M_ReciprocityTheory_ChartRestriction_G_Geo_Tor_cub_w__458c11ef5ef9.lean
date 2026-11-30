-- Prove2me | Theorems.hex_86.hex_4f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cub_w__458c11ef5ef9
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cub_w__458c11ef5ef9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:41:13.019979+00:00
-- url     : https://prove2.me/theorems/864ff277-1abc-51de-9d75-4759ceafce96
-- title:
--   P2 M Reciprocity Theory Chart Restriction G Geo Tor cub w  458c11ef5ef9: P2 M Reciprocity Theory Chart Restriction G Geo Tor cub w  458c11ef5ef9
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G Geo Tor cub w  458c11ef5ef9 construction uses the P2 M Reciprocity Theory Chart Restriction G Geo Tor cub w  458c11ef5ef9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/IsoVal.lean#L16-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/IsoVal.lean#L16-L93

import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_45.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] [IsCommMonObj A] [IsCommMonObj A'] {L : RigLB A}
  {L' : RigLB A'} (c : CubicalStr A L) (c' : CubicalStr A' L') {f : S' ⟶ S} {Φ : A'.left ⟶ A.left} (hG : GlobalFnsSt)
  (hA : IsAbelianScheme A') (gp : IsGrpPullback A' A f Φ) (w : LB.Iso L'.L (L.L.pull Φ)) (hwg : w.IsGen)
include hG hA hwg

theorem P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cub_w__458c11ef5ef9 {T' : Over S'} {z : T'.left} {J J'} (hJ : Good L.L z J) (hJ' : Good L'.L z J') (x x' y : T' ⟶ A') :
    val (L := L.L) (φ := thφ A (x3 A)) (ε := thε) c.t ((lift x (lift x' y)).left ≫ (cubeMapOf gp).F3) z J =
      (∏ I : thK.{0}, gw w ((lift x (lift x' y)).left ≫ thφ A' (x3 A') I) z
        (J (((lift x (lift x' y)).left ≫ thφ A' (x3 A') I) ≫ (cubeMapOf gp).F))
        (J' ((lift x (lift x' y)).left ≫ thφ A' (x3 A') I)) ^ thε I) * cubV c' z J' x x' y := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«Geo».«Tor».«cub_w₀» := P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cub_w__458c11ef5ef9
