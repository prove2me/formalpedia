-- Prove2me | Theorems.hex_c3.hex_dc.Thm_GlobalTheory_VB_IsSplitBy_isIso_pullbackEigenHom
-- name    : GlobalTheory.VB.IsSplitBy.isIso_pullbackEigenHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:57.331081+00:00
-- url     : https://prove2.me/theorems/c3dc31f3-20c9-5923-84b6-5d0df91ff6fe
-- title:
--   Is Split By: is Iso pullback Eigen Hom
-- statement:
--   The Is Split By construction uses the is Iso pullback Eigen Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean#L365-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean#L365-L380

import Mathlib
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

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
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
open scoped TensorProduct
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens}
variable {O : Type} [CommRing O] {k : Type} [Field k] {ι : Type}
variable {σ : ι → (O →+* k)}
variable [Algebra k Γ(X, ⊤)] (ρ : O →+* End F)
open GlobalTheory.VB.IsSplitBy
variable [DecidableEq ι] (h : IsSplitBy σ)
variable [Fintype ι]
omit [DecidableEq ι]
include h

theorem GlobalTheory.VB.IsSplitBy.isIso_pullbackEigenHom (f : Y ⟶ X) (j : ι) :
    IsIso (pullbackEigenHom ρ (scal X (σ j)) f) := by sorry
