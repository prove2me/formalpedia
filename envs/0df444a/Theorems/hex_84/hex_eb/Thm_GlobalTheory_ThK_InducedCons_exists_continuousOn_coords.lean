-- Prove2me | Theorems.hex_84.hex_eb.Thm_GlobalTheory_ThK_InducedCons_exists_continuousOn_coords
-- name    : GlobalTheory.ThK.InducedCons.exists_continuousOn_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:41:40.305984+00:00
-- url     : https://prove2.me/theorems/84eb2468-f4d8-57be-a41b-7111e5b04026
-- title:
--   Induced Cons: exists continuous On coords
-- statement:
--   The Induced Cons construction uses the exists continuous On coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneOrbitMeasure.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneOrbitMeasure.lean#L23-L42

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_18.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfClosedCoords
import Definitions.hex_0e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrbitMeasure
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.ThK.CuspTransfer
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InducedCons

theorem GlobalTheory.ThK.InducedCons.exists_continuousOn_coords {G S B : Type*} [TopologicalSpace G] [TopologicalSpace S] [TopologicalSpace B] [Nonempty S]
    {e : S → B} (he : IsClosedEmbedding e) {c : G → B} (hc : Continuous c) {T : Set (G × S)} (hT : IsClosed T)
    (hec : ∀ q ∈ T, e q.2 = c q.1) :
    IsClosed {g | ∃ s, (g, s) ∈ T} ∧ ∃ s : G → S, ContinuousOn s {g | ∃ s, (g, s) ∈ T} ∧ ∀ q ∈ T, s q.1 = q.2 := by sorry
