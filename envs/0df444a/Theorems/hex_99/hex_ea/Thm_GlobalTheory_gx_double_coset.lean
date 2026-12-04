-- Prove2me | Theorems.hex_99.hex_ea.Thm_GlobalTheory_gx_double_coset
-- name    : GlobalTheory.gx_double_coset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:56.600797+00:00
-- url     : https://prove2.me/theorems/99ea0fa4-4955-56eb-a632-f91440340738
-- title:
--   Global Theory: gx double coset
-- statement:
--   The Global Theory construction uses the gx double coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L157-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GxDoubleCoset.lean#L157-L173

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
open GlobalTheory
open GlobalTheory.GxConj

theorem GlobalTheory.gx_double_coset : ∀ (D : D7) (X : HidaSetting D) (u u' : D.what₂.Word) (γ g g' : X.B.I.Ginf), g ∈ X.SinfU u → g' ∈ X.SinfU u' → ∀ v : InfinitePlace X.B.I.F, GX X u u' 1 (g * γ * g'⁻¹) v = GX X u u' 1 γ v := by sorry
