-- Prove2me | Theorems.hex_87.hex_3b.Thm_GlobalTheory_FlagBasis_read_in_frame
-- name    : GlobalTheory.FlagBasis.read_in_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:06:17.501476+00:00
-- url     : https://prove2.me/theorems/873bf354-27d8-58f7-8037-1c6457613a85
-- title:
--   Flag Basis: read in frame
-- statement:
--   The Flag Basis construction uses the read in frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RestrictedBlockUnipotentSymmetric.lean#L109-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RestrictedBlockUnipotentSymmetric.lean#L109-L208

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlaceSetNotConjugatePlacesStatement
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagVecMemAndSpanStatement
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsModStatement
import Definitions.hex_da.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutationStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditionsStatement
import Definitions.hex_c2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumModStatement
import Definitions.hex_fc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryLiftedFlagBasisReduceModLevelStatement
import Definitions.hex_e7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagBasisDualStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDualStatement
import Definitions.hex_76.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSumStatement
import Definitions.hex_e3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralAdeleCongrZeroOfResiduesSquarefreeStatement
import Definitions.hex_4b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimesProductNotMemSqPlaceStatement
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimePlaceMemOrConjGenusTypePlaceSetStatement
import Definitions.hex_3c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralAdelePrescribedResiduesAndConjStatement
import Definitions.hex_19.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdditiveCharNeOneAtEachPrimeStatement
import Definitions.hex_80.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResidueSupportSinglePlaceToConjugatePairSlotStatement
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterResidueFieldsEqProdGenericShiftStatement
import Definitions.hex_b7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDiagonalFrameChangeUnweightingSymEdgesStatement
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV
open scoped TensorProduct

theorem GlobalTheory.FlagBasis.read_in_frame (I : AutInst) (g : ℕ) (hg : g ≠ 0) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) (hF : IsRefFrame I g e0 f0 z0 bw bwd ew) (hn : I.n = 2 * ρ + k + 1)
    (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (hβ : IsLiftFrame I g (flagVec e0 f0 z0 bw bwd) β)
    (Pg : Finset (Pl I.E)) (hdiv : ∀ PP ∈ Pg, (g : 𝓞 I.E) ∈ PP.asIdeal)
    (hN : ∀ s : Formalism.L2.Herm.intAf I.F I.E,
      (∀ PP ∈ Pg, resS I.F PP s = 0 ∧ resS I.F PP (sigInt I s) = 0) → ZMod' I g s)
    (psiEf : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F → ℂ) (hadd : ∀ x y, psiEf (x + y) = psiEf x * psiEf y)
    (hint : ∀ x ∈ IntAf I.F I.E, psiEf x = 1)
    (ψ0 : ∀ PP : Pl I.E, AddChar (kP PP) ℂ) (a₁ a₂ : ∀ PP : Pl I.E, kP PP) (ha : ∀ PP ∈ Pg, a₁ PP ≠ 0 ∧ a₂ PP ≠ 0)
    (hχ : ∀ s : Formalism.L2.Herm.intAf I.F I.E, star (psiEf (divN I g s.1)) =
      ∏ PP ∈ Pg, ψ0 PP (a₁ PP * resS I.F PP s + a₂ PP * resS I.F PP (sigInt I s))) :
    ∃ a : ∀ PP : Pl I.E, Fin I.n → Fin I.n → kP PP, (∀ PP ∈ Pg, ∀ i j, symEdge ρ k i j → a PP i j ≠ 0) ∧
      ∀ x : I.Gf, (x ∈ K2set I g e0 z0 bw ↔ (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β ∧
          ∀ PP ∈ Pg, redFn β PP x ∈ unipSym (kP PP) I.n ρ k) ∧
        (x ∈ K2set I g e0 z0 bw → star (chi2f I psiEf g e0 f0 z0 bw bwd x) =
          ∏ PP ∈ Pg, ψ0 PP (∑ i, ∑ j, if symEdge ρ k i j then
            a PP i j * ((redFn β PP x : GL (Fin I.n) (kP PP)) : Matrix (Fin I.n) (Fin I.n) (kP PP)) i j else 0)) := by sorry
