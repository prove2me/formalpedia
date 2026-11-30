-- Prove2me | Theorems.hex_8e.hex_3f.Thm_LateralTheory_DivDb_KeyPf_sys_conj
-- name    : LateralTheory.DivDb.KeyPf.sys_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:02.83205+00:00
-- url     : https://prove2.me/theorems/8e3fe60d-fed3-5e51-9e79-65158fe2b735
-- title:
--   Key Pf: sys conj
-- statement:
--   The Key Pf construction uses the sys conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SumMulSum.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SumMulSum.lean#L60-L73

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_1e.hex_df.Def_Development_EtaleCohomology_DivisorCycles_SumMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.KeyPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.KeyPf.sys_conj {p : Fin n → Mat C N} (hS : Sys p) (R Ri : Mat C N) (h1 : ∀ X, R * (Ri * X) = X)
    (h2 : ∀ X, Ri * (R * X) = X) : Sys (fun j => Ri * p j * R) := by sorry
