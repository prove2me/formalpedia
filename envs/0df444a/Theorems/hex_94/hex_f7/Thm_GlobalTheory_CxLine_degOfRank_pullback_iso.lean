-- Prove2me | Theorems.hex_94.hex_f7.Thm_GlobalTheory_CxLine_degOfRank_pullback_iso
-- name    : GlobalTheory.CxLine.degOfRank_pullback_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:39.413357+00:00
-- url     : https://prove2.me/theorems/94f7ea13-0557-56c7-90d6-db7034ca09fb
-- title:
--   Cx Line: deg Of Rank pullback iso
-- statement:
--   The Cx Line construction uses the deg Of Rank pullback iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegOfRankPullbackIso.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegOfRankPullbackIso.lean#L33-L41

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegOfRankPullbackIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option autoImplicit false
noncomputable section
open scoped GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.CxLine
variable {X Y : Scheme.{0}} (e : Y ≅ X)
variable {k : Type} [Field k] [Algebra k Γ(X, ⊤)] [Algebra k Γ(Y, ⊤)]

theorem GlobalTheory.CxLine.degOfRank_pullback_iso
    (hf : ∀ r : k, e.hom.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r)
    (G : X.Modules) (r : ℕ) :
    degOfRank k ((Scheme.Modules.pullback e.hom).obj G) r = degOfRank k G r := by sorry
