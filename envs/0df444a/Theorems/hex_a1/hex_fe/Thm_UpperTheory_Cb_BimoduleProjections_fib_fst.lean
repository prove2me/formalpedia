-- Prove2me | Theorems.hex_a1.hex_fe.Thm_UpperTheory_Cb_BimoduleProjections_fib_fst
-- name    : UpperTheory.Cb.BimoduleProjections.fib_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:50:02.640425+00:00
-- url     : https://prove2.me/theorems/a1fe6cb1-1e42-5e4f-997d-ee791af79187
-- title:
--   Bimodule Projections: fib fst
-- statement:
--   The Bimodule Projections construction uses the fib fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L69-L71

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

theorem UpperTheory.Cb.BimoduleProjections.fib_fst {Y1 Y0 B S : Scheme.{0}} (g : Y1 ⟶ Y0) (p : Y0 ⟶ B) (s : S ⟶ B) :
    fibMap g p s ≫ pullback.fst p s = pullback.fst (g ≫ p) s ≫ g := by sorry
