-- Prove2me | Theorems.hex_b7.hex_2b.Thm_GlobalTheory_FlagQ_toPt_comp_str
-- name    : GlobalTheory.FlagQ.toPt_comp_str
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:37:10.752783+00:00
-- url     : https://prove2.me/theorems/b72bc792-1fe9-591f-8c0f-8ff3c54bcc1e
-- title:
--   Flag Q: to Pt comp str
-- statement:
--   The Flag Q construction uses the to Pt comp str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectivePointFlagHom.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectivePointFlagHom.lean#L27-L34

import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_f5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectivePointFlagHom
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagQ

theorem GlobalTheory.FlagQ.toPt_comp_str (Y : GlobalTheory.ProjVar.Var ℚ) : toPt Y ≫ (GlobalTheory.ProjVar.proj ℚ 0).str = Y.str := by sorry
