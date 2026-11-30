-- Prove2me | Theorems.hex_9c.hex_74.Thm_P2M_LateralTheory_E_D2_WhitneyPf___eExpr_74766213accf
-- name    : P2M_LateralTheory_E_D2_WhitneyPf___eExpr_74766213accf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:18.207611+00:00
-- url     : https://prove2.me/theorems/9c745e85-925b-54de-aa43-8e74e4b8a6a0
-- title:
--   P2 M Lateral Theory E D2 Whitney Pf   e Expr 74766213accf: P2 M Lateral Theory E D2 Whitney Pf   e Expr 74766213accf
-- statement:
--   The P2 M Lateral Theory E D2 Whitney Pf   e Expr 74766213accf construction uses the P2 M Lateral Theory E D2 Whitney Pf   e Expr 74766213accf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L115-L120

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}

theorem P2M_LateralTheory_E_D2_WhitneyPf___eExpr_74766213accf (P : Collected q) {E : Spc} (h : Inv q E) (c d : ∀ j : ℕ, Ht q E (2 * j) j) (k : ℕ) :
    P.ι h k (eExpr c d k) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, P.ι h p.1 (c p.1) * P.ι h p.2 (d p.2) := by sorry

alias «LateralTheory».«E».«D2».«WhitneyPf».«ι_eExpr» := P2M_LateralTheory_E_D2_WhitneyPf___eExpr_74766213accf
