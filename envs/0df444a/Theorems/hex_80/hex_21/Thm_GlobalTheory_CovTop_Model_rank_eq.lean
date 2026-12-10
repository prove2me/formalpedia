-- Prove2me | Theorems.hex_80.hex_21.Thm_GlobalTheory_CovTop_Model_rank_eq
-- name    : GlobalTheory.CovTop.Model.rank_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:19:12.88726+00:00
-- url     : https://prove2.me/theorems/80218955-c6c7-53f9-94d6-5bcaa028dd21
-- title:
--   Model: rank eq
-- statement:
--   The Model construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoreGoodMatch.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoreGoodMatch.lean#L41-L41

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Core D} {j : ℕ} {Y : Deep T j} {e e' : ℕ} {o o' : ℝ}

theorem GlobalTheory.CovTop.Model.rank_eq (h : Y.Good e o) : D.R.r = (T.Q.Dw j).p + (T.Q.Dw j).q := by sorry
