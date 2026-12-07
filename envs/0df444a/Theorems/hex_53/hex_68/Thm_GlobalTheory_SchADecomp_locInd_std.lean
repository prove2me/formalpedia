-- Prove2me | Theorems.hex_53.hex_68.Thm_GlobalTheory_SchADecomp_locInd_std
-- name    : GlobalTheory.SchADecomp.locInd_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:08.278579+00:00
-- url     : https://prove2.me/theorems/5368f2c0-ce78-5050-bafa-a5635341af20
-- title:
--   Sch ADecomp: loc Ind std
-- statement:
--   The Sch ADecomp construction uses the loc Ind std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean#L137-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean#L137-L156

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicator
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchADecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SchADecomp.locInd_std {κ : Type} [Fintype κ] {N : ℕ} {c : FiniteAdeleRing (𝓞 F) F}
    (hNc : (N : FiniteAdeleRing (𝓞 F) F) * c = 1) (r : κ → FiniteAdeleRing (𝓞 F) F) :
    ∀ᶠ v in Filter.cofinite, locInd c r v = Set.indicator {x | ∀ j, x j ∈ v.adicCompletionIntegers F} 1 := by sorry
