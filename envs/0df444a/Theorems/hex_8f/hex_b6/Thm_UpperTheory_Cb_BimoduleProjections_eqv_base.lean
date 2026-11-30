-- Prove2me | Theorems.hex_8f.hex_b6.Thm_UpperTheory_Cb_BimoduleProjections_eqv_base
-- name    : UpperTheory.Cb.BimoduleProjections.eqv_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:58.021137+00:00
-- url     : https://prove2.me/theorems/8fb6f1b8-1035-5e82-b69d-a056814d2e37
-- title:
--   Bimodule Projections: eqv base
-- statement:
--   The Bimodule Projections construction uses the eqv base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L88-L92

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

theorem UpperTheory.Cb.BimoduleProjections.eqv_base {q : ℕ} {i : ℤ} {S S' : Scheme.{0}} (a : S' ⟶ S)
    (h : Eqv _ (sch.map (pullback.fst (𝟙 S) a)) (tw q i)) : Eqv _ (sch.map a) (tw q i) := by sorry
