-- Prove2me | Theorems.hex_5f.hex_2e.Thm_UpperTheory_Cb_BimoduleProjections_smooth_snd
-- name    : UpperTheory.Cb.BimoduleProjections.smooth_snd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:56.647932+00:00
-- url     : https://prove2.me/theorems/5f2e534a-3fd3-5c20-91e4-7a75490c1d43
-- title:
--   Bimodule Projections: smooth snd
-- statement:
--   The Bimodule Projections construction uses the smooth snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/GeometricFibreCohomologyConstant.lean#L112-L123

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

theorem UpperTheory.Cb.BimoduleProjections.smooth_snd {Y B S : Scheme.{0}} (p : Y ⟶ B) (V : B.Opens) (hp : Smooth (p ∣_ V)) (t : S ⟶ B)
    (ht : Set.range t ⊆ V) : Smooth (pullback.snd p t) := by sorry
