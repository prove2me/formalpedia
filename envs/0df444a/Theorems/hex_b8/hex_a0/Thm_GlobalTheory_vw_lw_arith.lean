-- Prove2me | Theorems.hex_b8.hex_a0.Thm_GlobalTheory_vw_lw_arith
-- name    : GlobalTheory.vw_lw_arith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:22:39.37568+00:00
-- url     : https://prove2.me/theorems/b8a00080-4bb0-5149-87c8-36e11afde6bb
-- title:
--   Global Theory: vw lw arith
-- statement:
--   The Global Theory construction uses the vw lw arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaceValuationLocalDegreeArithmetic.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaceValuationLocalDegreeArithmetic.lean#L18-L48

import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_3d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceValuationLocalDegreeArithmetic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.vw_lw_arith : ∀ {K : Type} [Field K] [NumberField K] [StarRing K],
    (∀ (w : HeightOneSpectrum (𝓞 K)) (a b : K), a ≠ 0 → b ≠ 0 → Formalism.DivisionValues.vw w (a * b) = Formalism.DivisionValues.vw w a + Formalism.DivisionValues.vw w b) ∧
    (∀ (w : HeightOneSpectrum (𝓞 K)) (m d : ℕ), 0 < d → m ∣ d →
      0 ≤ Formalism.DivisionValues.vw w (m : K) ∧ Formalism.DivisionValues.vw w (m : K) ≤ Formalism.DivisionValues.vw w (d : K)) ∧
    (∀ d : ℕ, 0 < d → {w : HeightOneSpectrum (𝓞 K) | Formalism.DivisionValues.vw w (d : K) ≠ 0}.Finite) ∧
    (∀ d : ℕ, 0 < d → ∀ s : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ w ∈ s, Formalism.DivisionValues.lw w * (Formalism.DivisionValues.vw w (d : K) : ℝ) ≤ Real.log d) := by sorry
