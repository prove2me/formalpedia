-- Prove2me | Theorems.hex_c7.hex_bf.Thm_GlobalTheory_UPoinc_USetup_isNoetherianRing_stalk
-- name    : GlobalTheory.UPoinc.USetup.isNoetherianRing_stalk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:27:05.747962+00:00
-- url     : https://prove2.me/theorems/c7bfab18-3da9-52a6-9ece-db0e6938382c
-- title:
--   USetup: is Noetherian Ring stalk
-- statement:
--   The USetup construction uses the is Noetherian Ring stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassicalTraitsFourierTermsAllLevels.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassicalTraitsFourierTermsAllLevels.lean#L16-L24

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_17.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFourierClassSumsDeeperLevelStatement
import Definitions.hex_bd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApproxOrbitSumsOfGaloisClassSumsStatement
import Definitions.hex_64.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassicalTraitsFourierTermsAllLevels
import Theorems.hex_b0.hex_12.Thm_GlobalTheory_LocM_Bdy_isNoetherianRing_stalk
import Theorems.hex_85.hex_f2.Thm_GlobalTheory_PowUnif_EvenAlong_stalk
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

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
open GlobalTheory GlobalTheory.UPoinc

theorem GlobalTheory.UPoinc.USetup.isNoetherianRing_stalk {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Geo.Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {C : UCompact Xo c} (X₁ : USetup C) (z₁ : X₁.M.Z) :
    IsNoetherianRing (X₁.M.Z.presheaf.stalk z₁) := by sorry
