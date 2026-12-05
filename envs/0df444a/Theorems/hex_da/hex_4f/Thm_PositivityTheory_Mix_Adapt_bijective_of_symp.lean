-- Prove2me | Theorems.hex_da.hex_4f.Thm_PositivityTheory_Mix_Adapt_bijective_of_symp
-- name    : PositivityTheory.Mix.Adapt.bijective_of_symp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T21:01:27.968704+00:00
-- url     : https://prove2.me/theorems/da4ff88d-1e80-5a12-bd86-e654a7ee79ad
-- title:
--   Adapt: bijective of symp
-- statement:
--   The Adapt construction uses the bijective of symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/AdaptC.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/AdaptC.lean#L16-L29

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt

theorem PositivityTheory.Mix.Adapt.bijective_of_symp {R κ : Type} [CommRing R] [Fintype κ] (T : ((κ → R) × (κ → R)) →ₗ[R] (κ → R) × (κ → R))
    (h : ∀ u w, (T u).1 ⬝ᵥ (T w).2 - (T w).1 ⬝ᵥ (T u).2 = u.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ u.2) : Function.Bijective T := by sorry
