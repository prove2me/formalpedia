-- Prove2me | Theorems.hex_b6.hex_70.Thm_GlobalTheory_T_exists_embedding_splitPrime_gridLocalTensorPlaces
-- name    : GlobalTheory.T.exists_embedding_splitPrime_gridLocalTensorPlaces
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:16:13.195909+00:00
-- url     : https://prove2.me/theorems/b6707ad5-0192-5b6c-9467-9706ac5cad9e
-- title:
--   T: exists embedding split Prime grid Local Tensor Places
-- statement:
--   The T construction uses the exists embedding split Prime grid Local Tensor Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingSplitPrimeGridLocalTensorPlacesStatement.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingSplitPrimeGridLocalTensorPlacesStatement.lean#L40-L43

import Mathlib
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingSplitPrimeGridLocalTensorPlaces
import Mathlib
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_f8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLatticeLocalBases
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSquareSkewSumSpaceIsSkewHermitianSelfDual
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeBlockDirectSumScaled
import Definitions.hex_43.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTauEOverRealPlaceStatement
import Definitions.hex_14.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridCharactersArchExponentsGapGtRankStatement
import Definitions.hex_a9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridSquareRankInequalitiesStatement
import Definitions.hex_f2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStandingStatement
import Definitions.hex_39.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCompletelyAuxiliaryPlaceOutsideFinsetStatement
import Definitions.hex_00.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareCharactersIsGoodGridPlacesStatement
import Definitions.hex_b2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceDataStatement
import Definitions.hex_5d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelConjugateDoubledStatement
import Definitions.hex_c9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareModelNegSpaceGoodSchroedingerStatement
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepDualPairCharactersBetaQuotientStatement
import Definitions.hex_a9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepSquarePairCharactersAlphaQuotientStatement
import Definitions.hex_c4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesOverSplitPlaces
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBlockSumSelfDualTraceSkewForm
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridCharacterQuotientNotUnramifiedOverBasePStatement
import Definitions.hex_26.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaDivBetaRamifiedFirstStatement
import Definitions.hex_41.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaDivBetaRamifiedAtLevelStatement
import Definitions.hex_ed.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingSplitPrimeGridLocalTensorPlacesStatement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram blkU conjU UB alpha beta blk)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple UAt ratU mat Acts SInf HasExp SplitsFully)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TripleSpaceW (conjSub)
open GlobalTheory.SkewLat (scLat pairLat)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_embedding_splitPrime_gridLocalTensorPlaces : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T} (_hL : L.Is μ₀) (t : T)
    (v : HeightOneSpectrum (𝓞 D.host.F)), (∃ w ∈ locPl G t, w.under (𝓞 D.host.F) = v) →
    ∃ τ : D.host.E →ₐ[D.host.F] Fv D.host.F v, ∀ w ∈ locPl G t, w.under (𝓞 D.host.F) = v → splitPrime τ = w := by sorry
