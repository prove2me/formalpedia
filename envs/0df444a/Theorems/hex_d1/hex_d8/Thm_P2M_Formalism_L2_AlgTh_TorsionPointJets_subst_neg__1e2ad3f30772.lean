-- Prove2me | Theorems.hex_d1.hex_d8.Thm_P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_neg__1e2ad3f30772
-- name    : P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_neg__1e2ad3f30772
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:41:50.591476+00:00
-- url     : https://prove2.me/theorems/d1d8af60-8e01-52bf-a37c-8fbbc39801ea
-- title:
--   P2 M Formalism L2 Alg Th Torsion Point Jets subst neg  1e2ad3f30772: P2 M Formalism L2 Alg Th Torsion Point Jets subst neg  1e2ad3f30772
-- statement:
--   The P2 M Formalism L2 Alg Th Torsion Point Jets subst neg  1e2ad3f30772 construction uses the P2 M Formalism L2 Alg Th Torsion Point Jets subst neg  1e2ad3f30772 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L60-L62

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_7d.hex_54.Thm_P2M_Formalism_L2_Th1_A_subst_neg__662fad9e4892
import Theorems.hex_12.hex_6c.Thm_P2M_Formalism_L2_Th1_D_BiextensionSums_subst_neg__523ff3cbd5a4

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
variable {K : Type} [Field K]

theorem P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_neg__1e2ad3f30772 {e : PowerSeries K} (hs : HasSubst e) (f : PowerSeries K) :
    subst e (-f) = -subst e f := by sorry

alias «Formalism».«L2».«AlgTh».«TorsionPointJets».«subst_neg'» := P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_neg__1e2ad3f30772
