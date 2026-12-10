-- Prove2me | Theorems.hex_54.hex_0c.Thm_GlobalTheory_CovTop_Model_abs_laOf
-- name    : GlobalTheory.CovTop.Model.abs_laOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:17:24.208893+00:00
-- url     : https://prove2.me/theorems/540c39b6-06f6-5efe-b01e-03570abf82d1
-- title:
--   Model: abs la Of
-- statement:
--   The Model construction uses the abs la Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoreGoodMatch.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoreGoodMatch.lean#L123-L129

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)
  (a : (E →+* ℂ) × ℕ → ℕ) (m : ℕ)

theorem GlobalTheory.CovTop.Model.abs_laOf (τ : Psi H) (k : Fin (Dw.p + Dw.q)) : |laOf Dw a (2 * m) τ k| =
    (if (k : ℕ) < Dw.p then a (τ.1, k) else a (conjEmb τ.1, Dw.q - 1 - ((k : ℕ) - Dw.p)) : ℕ) + m := by sorry
