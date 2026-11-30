-- Prove2me | Theorems.hex_5e.hex_e4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_pairMaj_inv
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.CC.pairMaj_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:16.768627+00:00
-- url     : https://prove2.me/theorems/5ee4bb51-c2a0-5696-bb29-3ed745073ea6
-- title:
--   CC: pair Maj inv
-- statement:
--   The CC construction uses the pair Maj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CompactCellConvergence/PairMajInv.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CompactCellConvergence/PairMajInv.lean#L18-L30

import Definitions.hex_7e.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_EtEquiv
import Definitions.hex_9f.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_KeyBound
import Definitions.hex_62.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_PolyProper5OfSteps
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_DoubleCosetDecomposition
import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_85.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_PairMajInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.C2
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.AmpDDPf.CC.pairMaj_inv (L : LocBessel k r) {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hγ : γ ∈ UH (Hpk k r)) (b : ℝ) {x : PairSp k r} (hx : Good L x)
    {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ RStab k r γ) :
    Formalism.MainNotions.S.Pv.AmpDD.pairMaj γ b (stabAct γ a x) = Formalism.MainNotions.S.Pv.AmpDD.pairMaj γ b x := by sorry
