-- Prove2me | Theorems.hex_a2.hex_a9.Thm_GlobalTheory_SelfDualFirstProjAny_exists_valuation_eq
-- name    : GlobalTheory.SelfDualFirstProjAny.exists_valuation_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:36:16.898422+00:00
-- url     : https://prove2.me/theorems/a2a9cf38-f8d5-5ad1-be03-3464c136503a
-- title:
--   Self Dual First Proj Any: exists valuation eq
-- statement:
--   The Self Dual First Proj Any construction uses the exists valuation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeInvariantVector.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfDualLatticeInvariantVector.lean#L11-L16

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_b0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalSubgroupFirstProjEqAnnihilator
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_5b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInvariantVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.SelfDualFirstProjAny

theorem GlobalTheory.SelfDualFirstProjAny.exists_valuation_eq (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    ∃ a : v.adicCompletion F, Valued.v a = WithZero.exp n := by sorry
