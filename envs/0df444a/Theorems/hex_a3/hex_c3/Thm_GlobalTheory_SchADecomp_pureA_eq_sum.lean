-- Prove2me | Theorems.hex_a3.hex_c3.Thm_GlobalTheory_SchADecomp_pureA_eq_sum
-- name    : GlobalTheory.SchADecomp.pureA_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:56:32.840482+00:00
-- url     : https://prove2.me/theorems/a3c3e8d9-76c8-5e6d-91ce-727fdd91de42
-- title:
--   Sch ADecomp: pure A eq sum
-- statement:
--   The Sch ADecomp construction uses the pure A eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean#L202-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicSchwartzFinitePureTensors.lean#L202-L267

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

theorem GlobalTheory.SchADecomp.pureA_eq_sum (κ : Type) [Fintype κ] (f : SInf F κ) (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ)
    (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    ∃ (N : ℕ) (c : FiniteAdeleRing (𝓞 F) F) (R : Finset (κ → FiniteAdeleRing (𝓞 F) F)),
      (N : FiniteAdeleRing (𝓞 F) F) * c = 1 ∧
      pureA F f g = ∑ r ∈ R, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (g r • f) (fun v => locInd c r v) := by sorry
