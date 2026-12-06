-- Prove2me | Theorems.hex_77.hex_7a.Thm_GlobalTheory_T_filtration_map_equivariant
-- name    : GlobalTheory.T.filtration_map_equivariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:32:01.362788+00:00
-- url     : https://prove2.me/theorems/777a0708-3bf0-5b73-af93-39cedc70e4fb
-- title:
--   T: filtration map equivariant
-- statement:
--   The T construction uses the filtration map equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationMapEquivariantStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationMapEquivariantStatement.lean#L6-L9

import Mathlib
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.filtration_map_equivariant : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V) (hN : KStable M.act N) (k : ℕ) (Z : Mat R S),
    IsKC Z → ∀ Ψ : (Fin k → NC R S) → N,
      phiN M.act N k (tAct k (restrAct M.act N hN) Z Ψ) = M.act Z (phiN M.act N k Ψ) := by sorry
