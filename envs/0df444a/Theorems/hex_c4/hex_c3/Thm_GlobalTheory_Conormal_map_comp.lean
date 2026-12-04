-- Prove2me | Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
-- name    : GlobalTheory.Conormal.map_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:30:11.484924+00:00
-- url     : https://prove2.me/theorems/c4c36ac4-e694-57f2-b97e-5039a7c363f9
-- title:
--   Conormal: map comp
-- statement:
--   The Conormal construction uses the map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffineOpenAndIsPushout.lean#L292-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffineOpenAndIsPushout.lean#L292-L300

import Mathlib
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self homOfLinear homOfLinear_app)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections appLEAlgebra)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.Conormal
variable {S S' S'' X X' X'' : Scheme.{0}}
variable {π : X ⟶ S} {e : S ⟶ X} {F F' : S.Modules} {U V V' : S.Opens} {W W' : X.Opens}
variable (he : e ≫ π = 𝟙 S)
variable {π' : X' ⟶ S} {e' : S ⟶ X'} {π'' : X'' ⟶ S} {e'' : S ⟶ X''} {φ : X' ⟶ X} {ψ : X'' ⟶ X'}
variable (he' : e' ≫ π' = 𝟙 S) (w : φ ≫ π = π') (we : e' ≫ φ = e)
include he

theorem GlobalTheory.Conormal.map_comp (he'' : e'' ≫ π'' = 𝟙 S) (w' : ψ ≫ π' = π'') (we' : e'' ≫ ψ = e')
    {χ : X'' ⟶ X} (hχ : ψ ≫ φ = χ) (w'' : χ ≫ π = π'') (we'' : e'' ≫ χ = e) :
    map he' w we ≫ map he'' w' we' = map he'' w'' we'' := by sorry
