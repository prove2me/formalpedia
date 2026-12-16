-- Prove2me | Theorems.hex_cd.hex_4f.Thm_GlobalTheory_T_sum_valuation_log_le_log_discriminant
-- name    : GlobalTheory.T.sum_valuation_log_le_log_discriminant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:26.721796+00:00
-- url     : https://prove2.me/theorems/cd4f464e-87bc-5320-955f-23c34413c683
-- title:
--   T: sum valuation log le log discriminant
-- statement:
--   The T construction uses the sum valuation log le log discriminant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumValuationLogLeLogDiscriminantStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumValuationLogLeLogDiscriminantStatement.lean#L7-L9

import Mathlib
import Definitions.hex_7a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminant
import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_ff.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminantStatement
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_valuation_log_le_log_discriminant : ∀ (D : D7) (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
    ∑ p ∈ T, vDiff D.host.E p * Real.log p ≤ Real.log D.host.rdE := by sorry
