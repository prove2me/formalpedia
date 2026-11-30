-- Prove2me | Theorems.hex_53.hex_bb.Thm_UpperTheory_Cb_BimoduleProjections_gen_pt
-- name    : UpperTheory.Cb.BimoduleProjections.gen_pt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:50:00.921211+00:00
-- url     : https://prove2.me/theorems/53bbd6d4-c112-5aa7-aad7-a091655fc2d6
-- title:
--   Bimodule Projections: gen pt
-- statement:
--   The Bimodule Projections construction uses the gen pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L214-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L214-L243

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

theorem UpperTheory.Cb.BimoduleProjections.gen_pt (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {k : Type} [Field k] (hq : IsUnit (q : k))
    {B Y0 Y1 : Scheme.{0}} [IsIntegral B] (b : B ⟶ Sp k) (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) (V : B.Opens) (hp : SmP p V)
    (hg : SmP (g ≫ p) V) {L : Type} [Field L] [IsAlgClosed L] (x : Sp L ⟶ B) (hx : Set.range x ⊆ V) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (y : Sp F ⟶ B), Set.range y ⊆ V ∧ (∀ u, y u = genericPoint B) ∧
      Same q i p g x y := by sorry
