-- Prove2me | Theorems.hex_c5.hex_83.Thm_UpperTheory_V_Pa_selmer_second_closed_under_limits
-- name    : UpperTheory.V.Pa.selmer_second_closed_under_limits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:30:01.767939+00:00
-- url     : https://prove2.me/theorems/c5830f37-15dc-5fbc-a99d-6e593d5a3b25
-- title:
--   Pa: selmer second closed under limits
-- statement:
--   The Pa construction uses the selmer second closed under limits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SelmerSecondClosedUnderLimits.lean#L228-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SelmerSecondClosedUnderLimits.lean#L228-L345

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_fd.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelmerSecondClosedUnderLimits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
open UpperTheory.V.Pa.SelmerClosedness

theorem UpperTheory.V.Pa.selmer_second_closed_under_limits :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (z : G.G₀ → Matrix (Fin n) (Fin n) (DD x.A k.g)), (∀ m, (fun g => (z g).map (x.redD k.g m)) ∈ Sel2 h (x.Am m) k) → z ∈ Sel2 h x.A k := by sorry
