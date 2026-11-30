-- Prove2me | Theorems.hex_cf.hex_2f.Thm_GlobalTheory_ApproxIdem_exists_trace_one
-- name    : GlobalTheory.ApproxIdem.exists_trace_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:23:33.802611+00:00
-- url     : https://prove2.me/theorems/cf2fe045-c83f-5174-81e2-29f85810304f
-- title:
--   Approx Idem: exists trace one
-- statement:
--   The Approx Idem construction uses the exists trace one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceOne.lean#L60-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceOne.lean#L60-L114

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Theorems.hex_b8.hex_00.Thm_Formalism_BasicNotions_Host_exists_trace_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.ApproxIdem

theorem GlobalTheory.ApproxIdem.exists_trace_one (D : D7) (p : ℕ) [Fact p.Prime] (h : Formalism.L2.Ker.SplitK D p) :
    ∃ (e : 𝓞 D.host.K) (k n : ℤ), (e : D.host.K) + conjK D e = 1 + p * k ∧ (e : D.host.K) * conjK D e = p * n := by sorry
