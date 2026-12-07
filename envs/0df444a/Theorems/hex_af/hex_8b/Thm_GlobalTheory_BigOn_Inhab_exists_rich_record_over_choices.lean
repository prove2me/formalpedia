-- Prove2me | Theorems.hex_af.hex_8b.Thm_GlobalTheory_BigOn_Inhab_exists_rich_record_over_choices
-- name    : GlobalTheory.BigOn.Inhab.exists_rich_record_over_choices
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:30:10.18505+00:00
-- url     : https://prove2.me/theorems/af8b67d7-ad81-5d4c-913d-681833bdbe34
-- title:
--   Inhab: exists rich record over choices
-- statement:
--   The Inhab construction uses the exists rich record over choices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRichRecordOverChoices.lean#L23-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRichRecordOverChoices.lean#L23-L75

import Mathlib
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TotientDvdCardUnitsQuot
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_18.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Inhab
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory.FieldSize GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 Formalism.L2.Pj Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons GlobalTheory.RunJoin
open GlobalTheory.Mem
open GlobalTheory.EX.OB
set_option maxHeartbeats 1000000

theorem GlobalTheory.BigOn.Inhab.exists_rich_record_over_choices (hR : GlobalTheory.NT.RayField) (eps cD ch : ℝ) (C : FC) (h0 : 0 < eps) (h1 : eps < 1 / 52)
    (hC : Std C) (hcD : 0 ≤ cD) (hch : 402 ≤ ch) : ∃ x0 : ℝ, ∀ (s : Scale) (P : PreCh) (q1 : ℕ)
      (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool) (Lv : LevCh P), s.eps = eps → x0 ≤ s.x →
      ChOK s C cD ch P q1 a b c → Lv.GamP = GamS C s P.R →
      ∃ D : D7, (JointQ D ∧ ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta (15 * classNumber D.host.E) ∈ FO D) ∧ Nonempty (ErrX D) ∧ DV.KapDef D ∧ HostArith D.host ∧
        ∃ L : SizeData₂ D, L.sc = s ∧ Val C cD ch L := by sorry
