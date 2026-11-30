-- Prove2me | Theorems.hex_c5.hex_32.Thm_UpperTheory_Cb_BimoduleProjections_same_alg
-- name    : UpperTheory.Cb.BimoduleProjections.same_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:54.568722+00:00
-- url     : https://prove2.me/theorems/c532ce0f-af1d-5616-bbc4-769a2e1c2428
-- title:
--   Bimodule Projections: same alg
-- statement:
--   The Bimodule Projections construction uses the same alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L125-L135

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections

theorem UpperTheory.Cb.BimoduleProjections.same_alg (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {B Y0 Y1 : Scheme.{0}} (p : Y0 ⟶ B) (g : Y1 ⟶ Y0)
    (V : B.Opens) (hp : SmP p V) (hg : SmP (g ≫ p) V) {L M : Type} [Field L] [IsAlgClosed L] [Field M] [IsAlgClosed M]
    (hq : IsUnit (q : L)) (x : Sp L ⟶ B) (hx : Set.range x ⊆ V) (f : L →+* M) :
    Same q i p g x (Spec.map (CommRingCat.ofHom f) ≫ x) := by sorry
