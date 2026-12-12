-- Prove2me | Theorems.hex_a0.hex_83.Thm_AnalyticReference_Deg_eval_antisymDelta_pos
-- name    : AnalyticReference.Deg.eval_antisymDelta_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:58:57.113155+00:00
-- url     : https://prove2.me/theorems/a083fa19-0724-512e-a276-e6d9df85d812
-- title:
--   Deg: eval antisym Delta pos
-- statement:
--   The Deg construction uses the eval antisym Delta pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/GapPolynomialPositive.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/GapPolynomialPositive.lean#L42-L47

import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformisedDegreePolynomialAntisymmetricStatement
import Definitions.hex_00.hex_0f.Def_Development_WeilBound_CoreStatements_FlagImmersions_HasPerConj
import Definitions.hex_06.hex_78.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsModelOfEq
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
import Definitions.hex_2b.hex_58.Def_Development_WeilBound_CoreStatements_FlagImmersions_PerCoord
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Definitions.hex_0c.hex_42.Def_Development_WeilBound_CoreStatements_FlagImmersions_RankLem
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_GenRigidOf
import Definitions.hex_9e.hex_82.Def_Development_WeilBound_CoreStatements_FlagImmersions_CountableBall
import Definitions.hex_bf.hex_e1.Def_Development_WeilBound_CoreStatements_FlagImmersions_Imports
import Definitions.hex_62.hex_32.Def_Development_WeilBound_CoreStatements_CentralCharts_FlagImmersion
import Definitions.hex_68.hex_4f.Def_Development_WeilBound_CoreStatements_CentralCharts_GapPolynomialPositive
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.Deg
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB

theorem AnalyticReference.Deg.eval_antisymDelta_pos {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (lam : Ψ × Fin N → ℝ)
    (h : ∀ τ (i k : Fin N), i < k → lam (τ, k) < lam (τ, i)) :
    0 < eval lam (GroundTheory.Heights₂.Heights.antisymDelta Ψ N) := by sorry
