-- Prove2me | Theorems.hex_55.hex_bf.Thm_UpperTheory_Cb_BimoduleProjections_same_all
-- name    : UpperTheory.Cb.BimoduleProjections.same_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:39.936119+00:00
-- url     : https://prove2.me/theorems/55bfb4fe-09f9-49be-9566-783ccebbf56b
-- title:
--   Bimodule Projections: same all
-- statement:
--   The Bimodule Projections construction uses the same all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L245-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L245-L252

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

theorem UpperTheory.Cb.BimoduleProjections.same_all (h2 : E2) (h3 : E3) {q : ℕ} [NeZero q] {i : ℤ} {k : Type} [Field k] (hq : IsUnit (q : k))
    {B Y0 Y1 : Scheme.{0}} [IsIntegral B] (b : B ⟶ Sp k) (p : Y0 ⟶ B) (g : Y1 ⟶ Y0) (V : B.Opens) (hp : SmP p V)
    (hg : SmP (g ≫ p) V) {L L' : Type} [Field L] [IsAlgClosed L] [Field L'] [IsAlgClosed L'] (x : Sp L ⟶ B)
    (x' : Sp L' ⟶ B) (hx : Set.range x ⊆ V) (hx' : Set.range x' ⊆ V) : Same q i p g x x' := by sorry
