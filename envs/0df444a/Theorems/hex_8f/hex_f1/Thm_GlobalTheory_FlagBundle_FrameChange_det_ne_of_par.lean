-- Prove2me | Theorems.hex_8f.hex_f1.Thm_GlobalTheory_FlagBundle_FrameChange_det_ne_of_par
-- name    : GlobalTheory.FlagBundle.FrameChange.det_ne_of_par
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:18:56.149489+00:00
-- url     : https://prove2.me/theorems/8ff181dc-a1ad-5260-b245-e57eacd47cf4
-- title:
--   Frame Change: det ne of par
-- statement:
--   The Frame Change construction uses the det ne of par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterion.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagParahoricRelativeCriterion.lean#L15-L20

import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.FlagBundle.FrameChange.det_ne_of_par {O : Subring K} {A B : GlobalTheory.FlagBundle.Mat m K}
    (h : GlobalTheory.FlagBundle.Par k O (A * B⁻¹)) (τ : ι) : (B τ).det ≠ 0 := by sorry
