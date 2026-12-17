-- Prove2me | Theorems.hex_5c.hex_12.Thm_GlobalTheory_FlagBundle_FrameChange_par_iff
-- name    : GlobalTheory.FlagBundle.FrameChange.par_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:25:28.003489+00:00
-- url     : https://prove2.me/theorems/5c12fb42-281c-5e2b-aeb6-8d92f79c4bc3
-- title:
--   Frame Change: par iff
-- statement:
--   The Frame Change construction uses the par iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterion.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterion.lean#L22-L41

import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.FrameChange
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.FrameChange.par_iff (O : Subring K) (A B A' : GlobalTheory.FlagBundle.Mat m K)
    (hA : GlobalTheory.FlagBundle.Par 0 O A) (hAB : GlobalTheory.FlagBundle.Par k ⊤ (A * B⁻¹)) :
    GlobalTheory.FlagBundle.Par 0 O A' ∧ GlobalTheory.FlagBundle.Par k ⊤ (A' * B⁻¹) ↔ GlobalTheory.FlagBundle.Par k O (A' * A⁻¹) := by sorry
