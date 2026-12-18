-- Prove2me | Theorems.hex_98.hex_2a.Thm_GlobalTheory_UPoinc_USetup_exists_finite_cover
-- name    : GlobalTheory.UPoinc.USetup.exists_finite_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:52:45.935128+00:00
-- url     : https://prove2.me/theorems/982a7534-8950-5d7b-ba90-3933a72e5bfb
-- title:
--   USetup: exists finite cover
-- statement:
--   The USetup construction uses the exists finite cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteRegularThetaSetupCover.lean#L53-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteRegularThetaSetupCover.lean#L53-L97

import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_8f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSpecializesSameFibreIsIntegralHom
import Definitions.hex_b9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRegularThetaSetupCover
import Theorems.hex_b3.hex_4e.Thm_GlobalTheory_CubicalFibreAmple_exists_finite_cover
import Theorems.hex_43.hex_f8.Thm_GlobalTheory_SectionsProduct_exists_finite_cover
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {C : UCompact Xo c}

theorem GlobalTheory.UPoinc.USetup.exists_finite_cover
    (h : ∀ x : Xo.XF c, ∃ (X' : USetup C) (w : X'.M.Z), X'.π w = C.i x ∧ X'.S.R ≤ X'.M.O w) :
    ∃ s : Set (USetup C), s.Finite ∧ ∀ x : Xo.XF c, ∃ X' ∈ s, x ∈ X'.cov := by sorry
