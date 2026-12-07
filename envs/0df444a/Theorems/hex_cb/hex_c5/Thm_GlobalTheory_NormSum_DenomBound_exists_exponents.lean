-- Prove2me | Theorems.hex_cb.hex_c5.Thm_GlobalTheory_NormSum_DenomBound_exists_exponents
-- name    : GlobalTheory.NormSum.DenomBound.exists_exponents
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:30.283154+00:00
-- url     : https://prove2.me/theorems/cbc5a950-dd8c-55a1-881e-e8154894f359
-- title:
--   Denom Bound: exists exponents
-- statement:
--   The Denom Bound construction uses the exists exponents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassSumDenominatorBoundOfCmThetaHypotheses.lean#L48-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassSumDenominatorBoundOfCmThetaHypotheses.lean#L48-L110

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairNormPadicValuationBoundStatement
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordIntOfJets
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassSumDenominatorBoundOfCmThetaHypotheses
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.DenomBound

theorem GlobalTheory.NormSum.DenomBound.exists_exponents (f N d Q : ℕ) (B L : ℝ) (S : Finset ℕ) (dl : ℕ → ℝ) (hf : 1 ≤ f) (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hL : 1 ≤ L) (hQ : 0 < Q) (h0 : ∀ l, 0 ≤ dl l) (hz : ∀ l, l ∉ S → dl l = 0)
    (hs : ∑ l ∈ S, dl l * Real.log l ≤ L) (hd : Real.log d ≤ 2 * L) :
    ∃ S' : Finset ℕ, Exponents S' (fun p => if p.Prime then expo_vp f N d Q B dl p else 0) (intBound 18 f N B L Q) := by sorry
