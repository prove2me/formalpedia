-- Prove2me | Theorems.hex_d1.hex_ca.Thm_Formalism_L2_SG_Pf_RowForm_RealDecompW_ker_triv
-- name    : Formalism.L2.SG.Pf.RowForm.RealDecompW.ker_triv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:06:29.706644+00:00
-- url     : https://prove2.me/theorems/d1cab4db-e81f-51b2-900a-84cf7bce3d25
-- title:
--   Real Decomp W: ker triv
-- statement:
--   The Real Decomp W construction uses the ker triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompW.lean#L46-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RealDecompW.lean#L46-L139

import Mathlib
import Definitions.hex_de.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianSumFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Definitions.hex_d9.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SpanPreservation
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianZZEqNeg
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_99.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecomp
import Definitions.hex_b3.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RealDecompW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.RealDecompW
open Formalism.L2.SG.RealObj
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.RowForm.RealDecompW.ker_triv (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (T T' : ℝ) (hG : Gv T T' Z ≠ 0)
    (α β : Fin (r + 1) → ℂ)
    (h1 : ∀ a, (if a = Fin.last r then -(T : ℂ) * α (Fin.last r) else 0) + ∑ b, Z a b * β b = 0)
    (h2 : ∀ a, ∑ b, star (Z b a) * α b + (if a = Fin.last r then -(T' : ℂ) * β (Fin.last r) else 0) = 0) :
    α = 0 ∧ β = 0 := by sorry
