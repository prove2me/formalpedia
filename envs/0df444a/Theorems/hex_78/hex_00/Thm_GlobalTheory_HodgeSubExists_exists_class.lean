-- Prove2me | Theorems.hex_78.hex_00.Thm_GlobalTheory_HodgeSubExists_exists_class
-- name    : GlobalTheory.HodgeSubExists.exists_class
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:20:01.382902+00:00
-- url     : https://prove2.me/theorems/78004490-5ba8-5888-b96e-8ab9d1c2c21f
-- title:
--   Hodge Sub Exists: exists class
-- statement:
--   The Hodge Sub Exists construction uses the exists class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeSubbundleCorrespondentExists.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeSubbundleCorrespondentExists.lean#L33-L56

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjective
import Definitions.hex_0a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExists
import Theorems.hex_96.hex_86.Thm_GlobalTheory_FrameTangent_tv_smul
import Theorems.hex_bf.hex_75.Thm_GlobalTheory_UTrans_Calc_tv_mul
import Theorems.hex_48.hex_37.Thm_GlobalTheory_UTrans_Calc_tv_smul
import Theorems.hex_c5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tv_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.HodgeSubExists
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.HodgeSubExists.exists_class (hLie : LieExact G) [Module.Finite R (primDR G)]
    [Module.Projective R (primDR G)] {N : Submodule R (primDR G)} (hN : IsCompl (PrimitiveSubmodule G) N)
    (tv : ∀ v : epsR R ⟶ G, IsTangent v → R)
    (tv_mul : ∀ v v' hv hv' hvv, tv (v * v') hvv = tv v hv + tv v' hv')
    (tv_smul : ∀ (r : R) v hv hrv, tv (GlobalTheory.GrpTangent.epsScale r ≫ v) hrv = r * tv v hv) :
    ∃ c ∈ PrimitiveSubmodule G, ∀ v (h : HdR G) (e : IsLieImage h v), h c = tv v e.1 := by sorry
