-- Prove2me | Theorems.hex_cf.hex_07.Thm_Formalism_L2_Col_fockN_euler
-- name    : Formalism.L2.Col.fockN_euler
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:33.812065+00:00
-- url     : https://prove2.me/theorems/cf07fec2-bda9-56e0-ab72-45b96aa3fe8c
-- title:
--   Col: fock N euler
-- statement:
--   The Col construction uses the fock N euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L130-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L130-L140

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.fockN_euler (τ : ι) (G : MvPolynomial (ι × Fin n × Fin n) ℂ) (c : ℕ) (hE : blkE τ G = (c : ℂ) • G) :
    ∑ a, ∑ t, fockN (pderiv (τ, a, t) G) = (c : ℝ) * fockN G := by sorry
