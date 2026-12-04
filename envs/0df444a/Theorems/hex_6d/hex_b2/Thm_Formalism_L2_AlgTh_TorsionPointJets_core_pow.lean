-- Prove2me | Theorems.hex_6d.hex_b2.Thm_Formalism_L2_AlgTh_TorsionPointJets_core_pow
-- name    : Formalism.L2.AlgTh.TorsionPointJets.core_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:42:12.125595+00:00
-- url     : https://prove2.me/theorems/6db263bf-a553-5bbf-ac96-c27ba1e2a9b9
-- title:
--   Torsion Point Jets: core pow
-- statement:
--   The Torsion Point Jets construction uses the core pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L200-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L200-L270

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem Formalism.L2.AlgTh.TorsionPointJets.core_pow (h2 : LogDerJets) (h3 : PowLogDer) {l e ph Fz G V : PowerSeries K} (h : IsLogPair l e)
    (hu : IsOneUnit (Formalism.G.unitBall K) (derivative K l)) (h0 : constantCoeff ph = 0)
    (hj : ∀ i, 1 ≤ i → jet l ph i ∈ Formalism.G.unitBall K)
    (hG : G = Formalism.L2.Th1.B.fExp ph * subst l Fz) (hF0 : ‖constantCoeff Fz‖ ≤ 1)
    (c : K) (hc : c ≠ 0) (M : ℕ) (hM : 0 < M) (hV0 : constantCoeff V = 1)
    (hVi : IntPS (Formalism.G.unitBall K) V) (hpow : G ^ M = C (c ^ M) * V) :
    ∀ n, ‖((n.factorial : ℕ) : K) * coeff n Fz‖ ≤ ‖(M : K)‖⁻¹ ^ n := by sorry
