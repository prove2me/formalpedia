-- Prove2me | Theorems.hex_62.hex_f3.Thm_GlobalTheory_CobRel_cocycle_rel_mod
-- name    : GlobalTheory.CobRel.cocycle_rel_mod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:16.110878+00:00
-- url     : https://prove2.me/theorems/62f38ad8-2e98-52e9-87ab-ab3a43cd57d5
-- title:
--   Cob Rel: cocycle rel mod
-- statement:
--   The Cob Rel construction uses the cocycle rel mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryDegreePartCocycleModIdeal.lean#L46-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoboundaryDegreePartCocycleModIdeal.lean#L46-L166

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ba.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdealStatement
import Definitions.hex_75.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOneStatement
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroupsStatement
import Definitions.hex_21.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroupsStatement
import Definitions.hex_62.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement
import Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement
import Definitions.hex_f9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryDegreePartCocycleModIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobRel

theorem GlobalTheory.CobRel.cocycle_rel_mod : ∀ (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O) (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (N : Ideal B) (m : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) Q), (∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree < m → ∃ b ∈ N, coeff α c = algebraMap B Q b) → In N (cob2 (up Q μ) c) → ∀ n : Fin d →₀ ℕ, n.degree = m → ∀ a b : Fin d →₀ ℕ, a ≠ 0 → b ≠ 0 → a + b ≤ n → a + b ≠ n → ∃ r ∈ N, (∏ i, Nat.choose ((a + b) i) (a i) : Q) * coeff (Finsupp.sumElim (a + b) (n - (a + b))) c - (∏ i, Nat.choose ((n - a) i) (b i) : Q) * coeff (Finsupp.sumElim a (n - a)) c = algebraMap B Q r := by sorry
