-- Prove2me | Theorems.hex_78.hex_02.Thm_LateralTheory_E_E8_ExciseCut_ConeZeroPf_pull_toHom
-- name    : LateralTheory.E.E8.ExciseCut.ConeZeroPf.pull_toHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:18.322629+00:00
-- url     : https://prove2.me/theorems/78026861-248a-59ec-9807-114ca3f7c868
-- title:
--   Cone Zero Pf: pull to Hom
-- statement:
--   The Cone Zero Pf construction uses the pull to Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeZeroPf.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafConeZeroPf.lean#L27-L35

import Definitions.hex_68.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LeafExciseCut
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC Pretriangulated
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.ExciseCut LateralTheory.E.E8.ExciseCut.ConeZeroPf
universe u v
variable (R : Type) [CommRing R]

theorem LateralTheory.E.E8.ExciseCut.ConeZeroPf.pull_toHom {K L : Cx R} (φ : K ⟶ L) (F : Shv R) (n : ℤ) (x : HK R L F n) :
    CohomologyClass.toHom (HK.pull R φ F n x) =
      (HomotopyCategory.quotient _ _).map φ ≫ CohomologyClass.toHom x := by sorry
