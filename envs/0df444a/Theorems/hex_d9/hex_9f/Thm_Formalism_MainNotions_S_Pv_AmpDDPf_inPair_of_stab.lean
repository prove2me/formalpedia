-- Prove2me | Theorems.hex_d9.hex_9f.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_inPair_of_stab
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.inPair_of_stab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:44.23127+00:00
-- url     : https://prove2.me/theorems/d99f148e-6289-5ca9-9866-bb8381a161ea
-- title:
--   Amp DDPf: in Pair of stab
-- statement:
--   The Amp DDPf construction uses the in Pair of stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/InPairOfStab.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/InPairOfStab.lean#L22-L34

import Definitions.hex_d1.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_IntegralRankOneProd
import Definitions.hex_17.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirrorDecomposition_HpkRowEsI
import Definitions.hex_40.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_SfiniteMuN
import Definitions.hex_cb.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_InPairOfStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem Formalism.MainNotions.S.Pv.AmpDDPf.inPair_of_stab (L : LocBessel k r) {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    {p : PairSp k r} {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ RStab k r γ) (hp : InPair L (stabAct γ a p)) : InPair L p := by sorry
