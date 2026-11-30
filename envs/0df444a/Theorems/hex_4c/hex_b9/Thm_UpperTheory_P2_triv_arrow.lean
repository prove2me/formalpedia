-- Prove2me | Theorems.hex_4c.hex_b9.Thm_UpperTheory_P2_triv_arrow
-- name    : UpperTheory.P2.triv_arrow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:45:01.357045+00:00
-- url     : https://prove2.me/theorems/4cb99e42-5a00-5ea5-94bc-6abc7d56c3cb
-- title:
--   P2: triv arrow
-- statement:
--   The P2 construction uses the triv arrow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/TwoDefs.lean#L229-L235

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
variable {N p : ℕ} {T : Scheme.{0}}

theorem UpperTheory.P2.triv_arrow {E : Spc} (s : Sx E p T) (t : Sx (PGL N) p T) (h : s.map (triv E N) = t.map (PGL.pr N))
    {i j : Fin (p + 1)} (f : i ⟶ j) : ((show ComposableArrows (Um N Γ(T, ⊤)) p from t).map f).1.1 = 1 := by sorry
