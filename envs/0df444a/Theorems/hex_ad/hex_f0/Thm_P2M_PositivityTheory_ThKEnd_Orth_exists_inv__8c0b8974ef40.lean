-- Prove2me | Theorems.hex_ad.hex_f0.Thm_P2M_PositivityTheory_ThKEnd_Orth_exists_inv__8c0b8974ef40
-- name    : P2M_PositivityTheory_ThKEnd_Orth_exists_inv__8c0b8974ef40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:41:09.13388+00:00
-- url     : https://prove2.me/theorems/adf07548-7505-5d78-a4a2-84423ff48e63
-- title:
--   P2 M Positivity Theory Th KEnd Orth exists inv  8c0b8974ef40: P2 M Positivity Theory Th KEnd Orth exists inv  8c0b8974ef40
-- statement:
--   The P2 M Positivity Theory Th KEnd Orth exists inv  8c0b8974ef40 construction uses the P2 M Positivity Theory Th KEnd Orth exists inv  8c0b8974ef40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/ActsOfReads.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/ActsOfReads.lean#L34-L42

import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc
import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_dc.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_ActsOfReads
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open GlobalTheory.SplitFlip PositivityTheory.KCo
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n n' d : ℕ}

theorem P2M_PositivityTheory_ThKEnd_Orth_exists_inv__8c0b8974ef40 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : (X → ℂ) →ₗ[ℂ] (Y → ℂ)}
    (hb : Set.BijOn ι (SB X : Set _) (SB Y : Set _)) : ∃ j : (Y → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ Φ ∈ SB Y, j Φ ∈ SB X ∧ ι (j Φ) = Φ) ∧ ∀ φ ∈ SB X, j (ι φ) = φ := by sorry

alias «PositivityTheory».«ThKEnd».«Orth».«exists_inv'» := P2M_PositivityTheory_ThKEnd_Orth_exists_inv__8c0b8974ef40
