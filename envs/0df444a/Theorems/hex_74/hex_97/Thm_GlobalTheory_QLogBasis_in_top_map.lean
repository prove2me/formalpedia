-- Prove2me | Theorems.hex_74.hex_97.Thm_GlobalTheory_QLogBasis_in_top_map
-- name    : GlobalTheory.QLogBasis.in_top_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:04:18.562483+00:00
-- url     : https://prove2.me/theorems/7497b5c8-a357-530d-8f93-e5c46b1be608
-- title:
--   QLog Basis: in top map
-- statement:
--   The QLog Basis construction uses the in top map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedQuasiLogBasisPDivGroupLieDual.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedQuasiLogBasisPDivGroupLieDual.lean#L57-L65

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiLogarithmLieAddPSmulStatement
import Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupChartIntegralAdditiveSeriesEqZeroStatement
import Definitions.hex_46.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmGenerationOfDivisionStepPadicStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDivisionStepDecompositionStatement
import Definitions.hex_14.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedQuasiLogBasisPDivGroupLieDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogBasis
variable {O E : Type} [CommRing O] [CommRing E] [Algebra O E] {d : ℕ}
  (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O)
variable {μ}

theorem GlobalTheory.QLogBasis.in_top_map {σ : Type} {f : MvPowerSeries σ E} (hf : In (⊤ : Ideal O) f) :
    ∃ s : MvPowerSeries σ O, f = map (algebraMap O E) s := by sorry
