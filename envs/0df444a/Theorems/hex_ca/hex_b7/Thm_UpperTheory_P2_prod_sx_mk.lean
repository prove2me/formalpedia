-- Prove2me | Theorems.hex_ca.hex_b7.Thm_UpperTheory_P2_prod_sx_mk
-- name    : UpperTheory.P2.prod_sx_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:55.922922+00:00
-- url     : https://prove2.me/theorems/cab7b26e-49bc-5660-8dfd-30e7d2d12f1b
-- title:
--   P2: prod sx mk
-- statement:
--   The P2 construction uses the prod sx mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L201-L206

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2

theorem UpperTheory.P2.prod_sx_mk {A B : Spc} {p : ℕ} {T : Scheme.{0}} (a : Sx A p T) (b : Sx B p T) :
    ∃ x : Sx (A ⨯ B) p T, x.map prod.fst = a ∧ x.map prod.snd = b := by sorry
