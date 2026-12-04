-- Prove2me | Theorems.hex_4c.hex_4d.Thm_P2M_Formalism_L2_S_Pv_SchurTens_fdegOf_eq__a54377a670b3
-- name    : P2M_Formalism_L2_S_Pv_SchurTens_fdegOf_eq__a54377a670b3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:56:46.383098+00:00
-- url     : https://prove2.me/theorems/4c4dacd7-9f4b-573b-9ad6-ed98a59b1c47
-- title:
--   P2 M Formalism L2 S Pv Schur Tens fdeg Of eq  a54377a670b3: P2 M Formalism L2 S Pv Schur Tens fdeg Of eq  a54377a670b3
-- statement:
--   The P2 M Formalism L2 S Pv Schur Tens fdeg Of eq  a54377a670b3 construction uses the P2 M Formalism L2 S Pv Schur Tens fdeg Of eq  a54377a670b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SchurTensInst.lean#L41-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SchurTensInst.lean#L41-L64

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_5d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SchurTensRep
import Definitions.hex_e3.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SchurTensDense
import Definitions.hex_7d.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SchurTensInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SchurTens
open Formalism.L2.SG.Pf.EnergyAbs Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_Formalism_L2_S_Pv_SchurTens_fdegOf_eq__a54377a670b3 {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d : ℝ} (h : IsFdeg (Formalism.REAL.muG ε) σ d)
    {w : H} (hw : w ≠ 0) : fdegOf (Formalism.REAL.muG ε) σ w = d := by sorry

alias «Formalism».«L2».«S».«Pv».«SchurTens».«fdegOf_eq'» := P2M_Formalism_L2_S_Pv_SchurTens_fdegOf_eq__a54377a670b3
