-- Prove2me | Theorems.hex_61.hex_08.Thm_GlobalTheory_SeeConjChar_resT_cP_argT
-- name    : GlobalTheory.SeeConjChar.resT_cP_argT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:28:13.115066+00:00
-- url     : https://prove2.me/theorems/6108db7d-9243-5cd4-9bb2-2c83884b2a2a
-- title:
--   See Conj Char: res T c P arg T
-- statement:
--   The See Conj Char construction uses the res T c P arg T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueConjugatePlaceCharacterArgumentSignedSum.lean#L69-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ResidueConjugatePlaceCharacterArgumentSignedSum.lean#L69-L169

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CPAsIdeal
import Definitions.hex_74.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemDeeperLevelIffReductionsSymmetricUnipotentStatement
import Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairTable
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_f4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueConjugatePlaceHermitianFormAdjointStatement
import Definitions.hex_15.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueOtherInstanceFormFrameStabilizerMulVecStatement
import Definitions.hex_62.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueOtherInstanceFormFlagPairingEqSignedDeltaStatement
import Definitions.hex_fe.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OtherInstanceFormFlagPairingIntegralOnFrameLattiStatement
import Definitions.hex_40.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueConjugatePlaceHermitianDualBasisStabiliseStatement
import Definitions.hex_91.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateResidueFlagTermsReindexSymmetricEdgeStatement
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueConjugatePlaceCharacterArgumentSignedSum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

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
open GlobalTheory.SeeConjChar GlobalTheory.SeeConjChar.AtConj

theorem GlobalTheory.SeeConjChar.resT_cP_argT : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → ∀ β : GL (Fin (Yc D 0).rank) (EAf D), IsFrame β (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0) → (∀ PP ∈ R.Pg, RedIs β PP (flagAt X h PP)) → ∀ PP ∈ R.Pg, ∀ κ : GA D (Yc D 0), finE (Yc D 0) κ ∈ St β → ((iotaX X h).toMulEquiv κ).2 ∈ X.K2 → GlobalTheory.SeeConjChar.resT (GlobalTheory.IdemSupport.cP PP) (GlobalTheory.SeeConjChar.argT X h (finE (Yc D 0) κ)) = GlobalTheory.SeeConjChar.conjRes PP (∑ i, ∑ j, if symEdge D.R.rS D.R.k i j then ((GlobalTheory.SeeConjChar.wB D.R.rS D.R.k (GlobalTheory.SeeConjChar.sideAt X h PP) i j : ℤ) : kP PP) * ((upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP (finE (Yc D 0) κ)) : GL (Fin D.R.r) (kP PP)).val i j) else 0) := by sorry
