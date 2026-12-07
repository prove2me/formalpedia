-- Prove2me | Theorems.hex_d5.hex_18.Thm_GlobalTheory_SeeConjRead_over_g
-- name    : GlobalTheory.SeeConjRead.over_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:57:35.685871+00:00
-- url     : https://prove2.me/theorems/d51847f2-274d-5931-9fe0-7366285cd3a3
-- title:
--   See Conj Read: over g
-- statement:
--   The See Conj Read construction uses the over g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFrameReductionEqFlagBasisOtherInstance.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFrameReductionEqFlagBasisOtherInstance.lean#L32-L43

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairTable
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameLiftingPrescribedReductionsStatement
import Definitions.hex_2e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardFrameIntegralityConditionsStatement
import Definitions.hex_24.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagPairingTableDiagonalModSmallStatement
import Definitions.hex_c4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagPairingVectorsIntegralInFrameStatement
import Definitions.hex_55.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagPairingTableIdempotentComponentOneStatement
import Definitions.hex_ea.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagPairingTableIdempotentComponentNeOneStatement
import Definitions.hex_50.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameReductionEqFlagBasisOtherInstance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeConjRead

theorem GlobalTheory.SeeConjRead.over_g {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type}
    [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (hL : R.toLevCh.Is A.μ0) {Q : Pl D.host.E}
    (hQ : Q ∈ R.Pg) : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ Q.asIdeal := by sorry
