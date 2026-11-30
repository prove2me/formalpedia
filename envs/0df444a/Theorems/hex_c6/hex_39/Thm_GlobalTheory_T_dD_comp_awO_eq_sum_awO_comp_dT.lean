-- Prove2me | Theorems.hex_c6.hex_39.Thm_GlobalTheory_T_dD_comp_awO_eq_sum_awO_comp_dT
-- name    : GlobalTheory.T.dD_comp_awO_eq_sum_awO_comp_dT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:48.843521+00:00
-- url     : https://prove2.me/theorems/c6390772-0da1-56ef-98ce-78b50c02849f
-- title:
--   T: d D comp aw O eq sum aw O comp d T
-- statement:
--   The T construction uses the d D comp aw O eq sum aw O comp d T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwOCommDStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwOCommDStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommDStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dD_comp_awO_eq_sum_awO_comp_dT : ∀ (n a b : ℕ), a + b = n → dD (n + 1) n ≫ awO n a b = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), awO (n + 1) x.1 x.2 ≫ dT x.1 x.2 a b := by sorry
