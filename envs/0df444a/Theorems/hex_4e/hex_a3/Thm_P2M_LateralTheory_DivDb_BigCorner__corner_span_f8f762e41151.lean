-- Prove2me | Theorems.hex_4e.hex_a3.Thm_P2M_LateralTheory_DivDb_BigCorner__corner_span_f8f762e41151
-- name    : P2M_LateralTheory_DivDb_BigCorner__corner_span_f8f762e41151
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:54.467459+00:00
-- url     : https://prove2.me/theorems/4ea3257f-0825-5794-b368-0857704d7aaf
-- title:
--   P2 M Lateral Theory Div Db Big Corner  corner span f8f762e41151: P2 M Lateral Theory Div Db Big Corner  corner span f8f762e41151
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  corner span f8f762e41151 construction uses the P2 M Lateral Theory Div Db Big Corner  corner span f8f762e41151 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L63-L75

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}

theorem P2M_LateralTheory_DivDb_BigCorner__corner_span_f8f762e41151 (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (p : Fin n → Mat C N)
    (hC : Corner A p) (hN : Normd ρ A)
    (hyp : ∀ g i, (∃ a ∈ A, p i * a * (ρ g : Mat C N) * p i ≠ 0) → ∃ w ∈ A, p i * (ρ g : Mat C N) = p i * w)
    (i : Fin n) {x : Mat C N} (hx : x ∈ Submodule.span C (gens ρ A)) : ∃ c : C, p i * x * p i = c • p i := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«corner_span» := P2M_LateralTheory_DivDb_BigCorner__corner_span_f8f762e41151
