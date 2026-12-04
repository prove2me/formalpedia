-- Prove2me | Theorems.hex_ce.hex_a6.Thm_GlobalTheory_GxConj_fam_castSucc
-- name    : GlobalTheory.GxConj.fam_castSucc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:09:27.58813+00:00
-- url     : https://prove2.me/theorems/cea61879-204c-5dae-ac9e-1606e3c9431c
-- title:
--   Gx Conj: fam cast Succ
-- statement:
--   The Gx Conj construction uses the fam cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L96-L97

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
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

theorem GlobalTheory.GxConj.fam_castSucc (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (a : Fin r) : fam e z a.castSucc = e a := by sorry
