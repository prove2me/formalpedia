-- Prove2me | Theorems.hex_b2.hex_65.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_sum_l
-- name    : Formalism.L2.SG.Pf.NcReal.JX.FR.fr_sum_l
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:35.334576+00:00
-- url     : https://prove2.me/theorems/b265b109-931a-5936-a743-1694a2b3be61
-- title:
--   FR: fr sum l
-- statement:
--   The FR construction uses the fr sum l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/PjFrameRow.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/PjFrameRow.lean#L97-L104

import Mathlib
import Definitions.hex_d0.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameRow
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.FR
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.Pf.NcReal.JX.FR.fr_sum_l {ι : Type*} (s : Finset ι) (y : Fin n → ℂ) (f : ι → Fin n → ℂ) :
    hJ ε (∑ i ∈ s, f i) y = ∑ i ∈ s, hJ ε (f i) y := by sorry
