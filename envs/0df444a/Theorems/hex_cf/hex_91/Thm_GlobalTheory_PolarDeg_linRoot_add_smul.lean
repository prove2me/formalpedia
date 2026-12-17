-- Prove2me | Theorems.hex_cf.hex_91.Thm_GlobalTheory_PolarDeg_linRoot_add_smul
-- name    : GlobalTheory.PolarDeg.linRoot_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:02:11.648402+00:00
-- url     : https://prove2.me/theorems/cf91d1d5-eedb-51f1-b774-5f397fb061a3
-- title:
--   Polar Deg: lin Root add smul
-- statement:
--   The Polar Deg construction uses the lin Root add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L76-L80

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.PolarDeg
open MvPolynomial

theorem GlobalTheory.PolarDeg.linRoot_add_smul {ι : Type} [Fintype ι] {N : ℕ} (u w : ι → Fin N → ℝ) (t : ℝ) :
    Formalism.DegreeFormula.linRoot (u + t • w) = C t * Formalism.DegreeFormula.linRoot w + Formalism.DegreeFormula.linRoot u := by sorry
