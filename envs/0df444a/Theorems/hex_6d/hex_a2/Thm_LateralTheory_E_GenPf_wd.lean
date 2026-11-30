-- Prove2me | Theorems.hex_6d.hex_a2.Thm_LateralTheory_E_GenPf_wd
-- name    : LateralTheory.E.GenPf.wd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:29:27.015684+00:00
-- url     : https://prove2.me/theorems/6da23329-cb85-58cd-9af7-52c0aff6bda2
-- title:
--   Gen Pf: wd
-- statement:
--   The Gen Pf construction uses the wd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L105-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L105-L123

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf

theorem LateralTheory.E.GenPf.wd (hR : RootPow) {q : ℕ} {j k l : ℤ} (h : j + k = l) {X : Scheme.{0}} (ζ ξ : Prim q Γ(X, ⊤))
    (c d c' d' : ULift.{1} (ZMod q)) (h1 : c • twGen j ζ = c' • twGen j ξ) (h2 : d • twGen k ζ = d' • twGen k ξ) :
    (c * d) • twGen l ζ = (c' * d') • twGen l ξ := by sorry
