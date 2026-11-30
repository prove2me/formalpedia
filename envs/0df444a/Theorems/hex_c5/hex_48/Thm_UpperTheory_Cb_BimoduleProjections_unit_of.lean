-- Prove2me | Theorems.hex_c5.hex_48.Thm_UpperTheory_Cb_BimoduleProjections_unit_of
-- name    : UpperTheory.Cb.BimoduleProjections.unit_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:56.656384+00:00
-- url     : https://prove2.me/theorems/c5480f8a-4060-51fe-a29a-3405e630ddf5
-- title:
--   Bimodule Projections: unit of
-- statement:
--   The Bimodule Projections construction uses the unit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L108-L110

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

theorem UpperTheory.Cb.BimoduleProjections.unit_of {k R : Type} [Field k] [CommRing R] {q : ℕ} (hq : IsUnit (q : k)) {B : Scheme.{0}} (b : B ⟶ Sp k)
    (t : Sp R ⟶ B) : IsUnit (q : R) := by sorry
