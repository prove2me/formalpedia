-- Prove2me | Theorems.hex_c3.hex_c2.Thm_GlobalTheory_PrimIdeal_tau_tmul
-- name    : GlobalTheory.PrimIdeal.tau_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:37:09.53112+00:00
-- url     : https://prove2.me/theorems/c3c25848-c702-5164-bddb-7b170fe9a745
-- title:
--   Prim Ideal: tau tmul
-- statement:
--   The Prim Ideal construction uses the tau tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoefficientExtensionH2Class.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoefficientExtensionH2Class.lean#L25-L26

import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoefficientExtensionH2Class
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrimIdeal
variable {R : Type} [CommRing R] (I : Ideal R)
variable (B : Type) [CommRing B] [Algebra R B]

theorem GlobalTheory.PrimIdeal.tau_tmul (i : I) (b : B) : tau I B (i ⊗ₜ b) = (i : R) • b := by sorry
