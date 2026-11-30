-- Prove2me | Theorems.hex_a9.hex_b4.Thm_UpperTheory_P2_vx_prop
-- name    : UpperTheory.P2.vx_prop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:07.371618+00:00
-- url     : https://prove2.me/theorems/a9b4cdd0-d777-56ae-bab5-cae9899ec0d9
-- title:
--   P2: vx prop
-- statement:
--   The P2 construction uses the vx prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L90-L93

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

theorem UpperTheory.P2.vx_prop {N p : ℕ} {T : Scheme.{0}} (x : Sx (Dv N) p T) {i j : Fin (p + 1)} (hij : i ≤ j) :
    ∃ u : Γ(T, ⊤)ˣ, (vx x i).1 = (u : Γ(T, ⊤)) • (vx x j).1 := by sorry
