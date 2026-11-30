-- Prove2me | Theorems.hex_d2.hex_3c.Thm_LateralTheory_KummerTheory_twGen_zero_indep
-- name    : LateralTheory.KummerTheory.twGen_zero_indep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:29.147988+00:00
-- url     : https://prove2.me/theorems/d23c0257-5593-5cc4-8728-697782c83839
-- title:
--   Kummer Theory: tw Gen zero indep
-- statement:
--   The Kummer Theory construction uses the tw Gen zero indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimIsPrimitiveRoot.lean#L92-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimIsPrimitiveRoot.lean#L92-L109

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_b1.hex_45.Def_Development_EtaleCohomology_KummerTheory_PrimIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.twGen_zero_indep {q : ℕ} [NeZero q] {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) :
    twGen 0 ξ = twGen 0 ζ := by sorry
