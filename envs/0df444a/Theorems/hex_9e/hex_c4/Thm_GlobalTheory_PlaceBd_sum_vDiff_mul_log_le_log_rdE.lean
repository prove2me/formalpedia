-- Prove2me | Theorems.hex_9e.hex_c4.Thm_GlobalTheory_PlaceBd_sum_vDiff_mul_log_le_log_rdE
-- name    : GlobalTheory.PlaceBd.sum_vDiff_mul_log_le_log_rdE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:46:08.027472+00:00
-- url     : https://prove2.me/theorems/9ec4c04a-e456-5704-9810-addaf79d27e0
-- title:
--   Place Bd: sum v Diff mul log le log rd E
-- statement:
--   The Place Bd construction uses the sum v Diff mul log le log rd E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumValuationLogLeLogDiscriminant.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumValuationLogLeLogDiscriminant.lean#L8-L27

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatMulLogLeLog
import Definitions.hex_7a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminant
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
open GlobalTheory GlobalTheory.PlaceBd

theorem GlobalTheory.PlaceBd.sum_vDiff_mul_log_le_log_rdE :
    ∀ (D : D7) (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
    ∑ p ∈ T, vDiff D.host.E p * Real.log p ≤ Real.log D.host.rdE := by sorry
