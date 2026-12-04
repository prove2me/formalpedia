-- Prove2me | Theorems.hex_77.hex_59.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_sigmaFinite_smul__5b45b320429f
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_sigmaFinite_smul__5b45b320429f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:43.841331+00:00
-- url     : https://prove2.me/theorems/775958d0-cd60-52c8-afd0-3dd42f5b6d5d
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX sigma Finite smul  5b45b320429f: P2 M Formalism L2 SG Pf Nc Real JX sigma Finite smul  5b45b320429f
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX sigma Finite smul  5b45b320429f construction uses the P2 M Formalism L2 SG Pf Nc Real JX sigma Finite smul  5b45b320429f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXGauge.lean#L199-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXGauge.lean#L199-L204

import Mathlib
import Definitions.hex_b6.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXSig
import Definitions.hex_8e.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXUni
import Definitions.hex_b6.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RowsBij
import Definitions.hex_9b.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXGauge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf Formalism.MainNotions.S
variable {r k : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {P : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_sigmaFinite_smul__5b45b320429f {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {c : ℝ≥0∞}
    (hc : c ≠ ⊤) : SigmaFinite (c • μ) := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«sigmaFinite_smul'» := P2M_Formalism_L2_SG_Pf_NcReal_JX_sigmaFinite_smul__5b45b320429f
