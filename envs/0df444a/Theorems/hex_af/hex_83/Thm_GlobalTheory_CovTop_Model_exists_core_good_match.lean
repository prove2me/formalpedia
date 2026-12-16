-- Prove2me | Theorems.hex_af.hex_83.Thm_GlobalTheory_CovTop_Model_exists_core_good_match
-- name    : GlobalTheory.CovTop.Model.exists_core_good_match
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:22:46.889916+00:00
-- url     : https://prove2.me/theorems/af8368e0-daa0-565d-8d06-04c0a8e3aa15
-- title:
--   Model: exists core good match
-- statement:
--   The Model construction uses the exists core good match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoreGoodMatch.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoreGoodMatch.lean#L17-L26

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.CovTop.Model.exists_core_good_match (hO : OFull D) (hZ : OZeta D) (hV : VolTieG D) (h : 5 ≤ D.host.splitBound)
    (h15 : Nat.Coprime 15 (D.host.g 0 * D.host.g 1)) :
    ∃ T : CoreJ D, LawsJ T ∧ ∀ j, InR D j → ∀ e, ∃ (Y : Deep T.toCore j) (o : ℝ), Y.Good e o ∧ Y.Match ∧
      Y.d.l₂.M = D.host.g 0 * D.host.g 1 * 15 ^ e ∧ ¬ Y.Pull 1 0 := by sorry
