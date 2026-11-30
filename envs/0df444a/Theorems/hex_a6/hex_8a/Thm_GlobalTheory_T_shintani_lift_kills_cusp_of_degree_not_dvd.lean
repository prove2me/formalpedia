-- Prove2me | Theorems.hex_a6.hex_8a.Thm_GlobalTheory_T_shintani_lift_kills_cusp_of_degree_not_dvd
-- name    : GlobalTheory.T.shintani_lift_kills_cusp_of_degree_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:49:51.694043+00:00
-- url     : https://prove2.me/theorems/a68ab0e9-9a01-59b9-9ae7-18fd56915c45
-- title:
--   T: shintani lift kills cusp of degree not dvd
-- statement:
--   The T construction uses the shintani lift kills cusp of degree not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftKillsCuspOfDegreeNotDvd.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftKillsCuspOfDegreeNotDvd.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCuspidalVanishing
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_0f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspOfDegreeNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.shintani_lift_kills_cusp_of_degree_not_dvd : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (Module.finrank F F').Prime → s ≠ 1 → ∀ (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure F') (θ : AlgebraicClosure F' →* ℂ), (∀ x y : AlgebraicClosure F', x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ n k : ℕ, 0 < n → ¬ Module.finrank F F' ∣ n → Reg (Nat.card F) n k → Kills (shLift s (cusp (pullθ ι θ) n k)) (cusp θ n (k * ∑ i ∈ Finset.range (Module.finrank F F'), Nat.card F ^ (n * i))) := by sorry
