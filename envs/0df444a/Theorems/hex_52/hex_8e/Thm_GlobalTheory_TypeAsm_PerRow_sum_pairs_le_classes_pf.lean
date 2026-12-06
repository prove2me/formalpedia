-- Prove2me | Theorems.hex_52.hex_8e.Thm_GlobalTheory_TypeAsm_PerRow_sum_pairs_le_classes_pf
-- name    : GlobalTheory.TypeAsm.PerRow.sum_pairs_le_classes_pf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:48:16.046979+00:00
-- url     : https://prove2.me/theorems/528e740b-8bfb-595c-b78a-b40185167218
-- title:
--   Per Row: sum pairs le classes pf
-- statement:
--   The Per Row construction uses the sum pairs le classes pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairsDefiniteIsometryLeFrameClasses.lean#L23-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumPairsDefiniteIsometryLeFrameClasses.lean#L23-L90

import Mathlib
import Definitions.hex_9e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClsOmNonneg
import Definitions.hex_f7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairsWeightMulClassLeMulSum
import Definitions.hex_c5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFrameVectorMemCommonSubspace
import Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrEqvEquivalence
import Definitions.hex_30.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolPos
import Definitions.hex_83.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpaceStatement
import Definitions.hex_72.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinorsStatement
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_c2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameClassTermCountLeCardAutStatement
import Definitions.hex_77.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometryStatement
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOverRowCompatibleStatement
import Definitions.hex_23.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedNormalFormRelevantTermProofStatement
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormNormsMinorsEqLabelProofStatement
import Definitions.hex_cd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairsDefiniteIsometryLeFrameClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.RowsConc GlobalTheory.TypeAsm GlobalTheory.TypeAsm.PerRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.PerRow

theorem GlobalTheory.TypeAsm.PerRow.sum_pairs_le_classes_pf : ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), Std D large₂ →
    ∀ (W : Submodule D.host.E (VS D).V) (HW : Formalism.HermitianLatticeCounting.S6.HermSpace D.host.E W),
    GlobalTheory.DegAsm.IsEmb (F0 X u) HW W.subtype → ∀ (Λ : Submodule (𝓞 D.host.E) (VS D).V) (h : GTu Y u → (W ≃ₗ[D.host.E] W)),
    (∀ t ∈ relSet Y u, GlobalTheory.DegAsm.IsH (F0 X u) (Ft t) W.subtype t.lin (h t)) → ∀ (Sf : Finset (GTu Y u × GTu Y u)),
    (∀ p ∈ Sf, p ∈ (Y.tO u u).allPairs (relSet Y u) ∧ p.1.lam = Λ) →
    (∀ p ∈ Sf, ∀ q ∈ Sf, h p.1 * (h p.2)⁻¹ = h q.1 * (h q.2)⁻¹) →
    ∑ p ∈ Sf, wRow D (X.Fu u) p.1.lam' * (omT p.1 * omT p.2) ≤
      (∑ b ∈ Sf.image (fun p => frCls Λ p.1), clsOm Y u Λ b) * ∑ b ∈ Sf.image (fun p => frCls Λ p.2), clsOm Y u Λ b := by sorry
