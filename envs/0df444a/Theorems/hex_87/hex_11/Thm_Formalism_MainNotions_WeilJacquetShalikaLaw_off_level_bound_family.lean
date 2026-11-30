-- Prove2me | Theorems.hex_87.hex_11.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_off_level_bound_family
-- name    : Formalism.MainNotions.WeilJacquetShalikaLaw.off_level_bound_family
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:10:22.985661+00:00
-- url     : https://prove2.me/theorems/87116308-df42-5e51-860f-b753b9a287ea
-- title:
--   Weil Jacquet Shalika Law: off level bound family
-- statement:
--   The Weil Jacquet Shalika Law construction uses the off level bound family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean#L614-L629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean#L614-L629

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.WeilJacquetShalikaLaw.off_level_bound_family {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x)
    (hC : ∀ (u : (Fm.D x i).what₂.Word) (p : ℕ), Cand (Fm.D x i) (Fm.L x i) Fm.GK p → p ≠ ((Fm.D x i).mem u).A.T →
      GIdx (Fm.D x i).host ((Fm.D x i).mem u).A.T p)
    (hP : PairInt (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw)
    (h : Conclusion1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK (Fm.ex x hx i).cmp (Fm.X x i) (Fm.ex x hx i).tw
      (Fm.ex x hx i).lev (Fm.ex x hx i).errX Fm.cX.err 1) :
    ∀ u (w : (Fm.D x i).what₂.places.Pl), (Fm.D x i).what₂.places.resChar w ≠ ((Fm.D x i).mem u).A.T →
      (Fm.D x i).what₂.places.resChar w ∉ ({(Fm.D x i).host.g 0, (Fm.D x i).host.g 1} : Finset ℕ) →
      ∀ φ : ((Fm.D x i).div.Nu u).V, φ ∈ (Fm.L x i).NuLat u →
      ∀ F ∈ ((Fm.D x i).what₂.Mtilde ((Fm.D x i).what₂.muAt w)).carrier, F ∈ (Fm.D x i).what₂.V0 ((Fm.D x i).what₂.muAt w) →
        ∃ y : (Fm.D x i).what₂.LL,
          (Fm.D x i).what₂.embLL y = (Fm.D x i).what₂.perCol u ((Fm.D x i).what₂.muAt w) ((Fm.D x i).jN u φ) F ∧
          (y = 0 ∨ ur (Fm.D x i) w ((Fm.L x i).sg u w) ≤ (vAdd ((Fm.D x i).plEq w) y : ℝ)) := by sorry
