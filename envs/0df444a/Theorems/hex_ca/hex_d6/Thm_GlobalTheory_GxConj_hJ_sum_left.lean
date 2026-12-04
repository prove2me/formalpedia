-- Prove2me | Theorems.hex_ca.hex_d6.Thm_GlobalTheory_GxConj_hJ_sum_left
-- name    : GlobalTheory.GxConj.hJ_sum_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:23:31.488487+00:00
-- url     : https://prove2.me/theorems/cad6daba-7dc6-5776-b7ba-913663fbeebf
-- title:
--   Gx Conj: h J sum left
-- statement:
--   The Gx Conj construction uses the h J sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L123-L126

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}

theorem GlobalTheory.GxConj.hJ_sum_left {ι : Type*} [Fintype ι] (ε : Fin n → Bool) (s : ι → ℂ) (x : ι → Fin n → ℂ) (y : Fin n → ℂ) :
    hJ ε (∑ c, s c • x c) y = ∑ c, conj (s c) * hJ ε (x c) y := by sorry
