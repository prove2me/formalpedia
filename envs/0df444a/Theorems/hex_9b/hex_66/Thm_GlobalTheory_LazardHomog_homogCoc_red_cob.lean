-- Prove2me | Theorems.hex_9b.hex_66.Thm_GlobalTheory_LazardHomog_homogCoc_red_cob
-- name    : GlobalTheory.LazardHomog.homogCoc_red_cob
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:28:51.880677+00:00
-- url     : https://prove2.me/theorems/9b66a991-5d3a-5c27-a087-a3f2ad77e2f7
-- title:
--   Lazard Homog: homog Coc red cob
-- statement:
--   The Lazard Homog construction uses the homog Coc red cob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousCocycleAdditiveLawReductionCoboundary.lean#L33-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousCocycleAdditiveLawReductionCoboundary.lean#L33-L170

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesReductionModPrimeRulesStatement
import Definitions.hex_6f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionCommutesFormalGroupLawCoboundariesStatement
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneousStatement
import Definitions.hex_93.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleAdditiveEqCoboundaryAddStatement
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardOneVariableExistsWittLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSinglePairStatement
import Definitions.hex_0a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveTwoCocycleCoeffRelationsOnePairStatement
import Definitions.hex_0e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryOneAdditiveFormalGroupLawXPowStatement
import Definitions.hex_80.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCoboundaryOneAdditiveEqZeroOfDegreeStatement
import Definitions.hex_35.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousCocycleAdditiveLawReductionCoboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.LazardHomog

theorem GlobalTheory.LazardHomog.homogCoc_red_cob : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d N : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) k), 2 ≤ N → IsCoc (addLaw k d) c → (∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ c = 0) → ∃ h : MvPowerSeries (Fin d) (Fr p k), (∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α h = 0) ∧ Red p (cob1 (addLaw (Fr p k) d) h) c := by sorry
