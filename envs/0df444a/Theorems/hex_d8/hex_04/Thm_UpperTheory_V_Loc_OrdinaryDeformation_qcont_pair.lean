-- Prove2me | Theorems.hex_d8.hex_04.Thm_UpperTheory_V_Loc_OrdinaryDeformation_qcont_pair
-- name    : UpperTheory.V.Loc.OrdinaryDeformation.qcont_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:43:47.446948+00:00
-- url     : https://prove2.me/theorems/d804d46b-c703-57f3-9fda-3b635b02a631
-- title:
--   Ordinary Deformation: qcont pair
-- statement:
--   The Ordinary Deformation construction uses the qcont pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdinaryDeformation.lean#L144-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdinaryDeformation.lean#L144-L161

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {l : ℕ} [Fact l.Prime] {X : Type} [TopologicalSpace X]

theorem UpperTheory.V.Loc.OrdinaryDeformation.qcont_pair {V W W' : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
    [AddCommGroup W'] [Module ℚ_[l] W'] (f : V →ₗ[ℚ_[l]] W) (f' : V →ₗ[ℚ_[l]] W')
    (hf : ∀ x y, f x = f y → f' x = f' y → x = y) {c : X → V} (h : QCont l fun x => f (c x))
    (h' : QCont l fun x => f' (c x)) : QCont l c := by sorry
