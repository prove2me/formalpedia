-- Prove2me | Theorems.hex_6f.hex_f3.Thm_UpperTheory_Cb_BimoduleProjections_Same_trans
-- name    : UpperTheory.Cb.BimoduleProjections.Same.trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:58.324735+00:00
-- url     : https://prove2.me/theorems/6ff33dfb-95ca-5ce4-8566-85a0f7f1b384
-- title:
--   Same: trans
-- statement:
--   The Same construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L22-L24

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
variable {q : ℕ} {i : ℤ} {B Y0 Y1 : Scheme.{0}} {p : Y0 ⟶ B} {g : Y1 ⟶ Y0}

theorem UpperTheory.Cb.BimoduleProjections.Same.trans {S S' S'' : Scheme.{0}} {t : S ⟶ B} {t' : S' ⟶ B} {t'' : S'' ⟶ B} (h : Same q i p g t t')
    (h' : Same q i p g t' t'') : Same q i p g t t'' := by sorry
