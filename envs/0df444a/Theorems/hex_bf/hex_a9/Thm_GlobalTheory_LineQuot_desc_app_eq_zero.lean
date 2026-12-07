-- Prove2me | Theorems.hex_bf.hex_a9.Thm_GlobalTheory_LineQuot_desc_app_eq_zero
-- name    : GlobalTheory.LineQuot.desc_app_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:23.026486+00:00
-- url     : https://prove2.me/theorems/bfa90005-a442-5c0b-864a-e5832fba08c5
-- title:
--   Line Quot: desc app eq zero
-- statement:
--   The Line Quot construction uses the desc app eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRelationUniqueQuotient.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRelationUniqueQuotient.lean#L32-L46

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_5f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationUniqueQuotient
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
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
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineQuot
open GlobalTheory.Twist (resM app_resM sec_ext_of_cover)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {T : Scheme.{0}} {L Q : T.Modules} {N : ℕ}

theorem GlobalTheory.LineQuot.desc_app_eq_zero {k : Type} [CommRing k] {Q' : T.Modules} {φ : T ⟶ PSpace k N}
    {s : Fin (N + 1) → (L ⟶ Q)} {s' : Fin (N + 1) → (L ⟶ Q')} (hs : Rel φ s) (hs' : Rel φ s')
    {W : T.Opens} (i j : Fin (N + 1)) (hi : W ≤ φ ⁻¹ᵁ ProjSpace.chart k N i)
    (hj : Function.Injective ((s j).app W)) (u : Γ(⨁ fun _ : Fin (N + 1) => L, W))
    (h0 : (biproduct.desc s).app W u = 0) : (biproduct.desc s').app W u = 0 := by sorry
