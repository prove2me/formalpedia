-- Prove2me | Theorems.hex_60.hex_d5.Thm_GlobalTheory_WeilDeligne_WDRep_map_N_eigenspace
-- name    : GlobalTheory.WeilDeligne.WDRep.map_N_eigenspace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T16:52:03.291696+00:00
-- url     : https://prove2.me/theorems/60d50a0d-4278-5df8-af45-21cea9cc0de6
-- title:
--   WDRep: map N eigenspace
-- statement:
--   The WDRep construction uses the map N eigenspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MonodromyZeroOfWeilDeligneRepClassIff.lean#L360-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MonodromyZeroOfWeilDeligneRepClassIff.lean#L360-L364

import Mathlib
import Definitions.hex_82.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSemisimpleOfISupEigenspace
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable [IsAlgClosure E Ω]
open GlobalTheory.WeilDeligne.WDRep
variable {h : IsPlaceOver A w}
variable {V V' V'' V''' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  [AddCommGroup V''] [Module ℂ V''] [FiniteDimensional ℂ V'']
  [AddCommGroup V'''] [Module ℂ V'''] [FiniteDimensional ℂ V''']

theorem GlobalTheory.WeilDeligne.WDRep.map_N_eigenspace (a : WDRep h V) {φ : Weil h} (hφ : deg φ = 1) {α : ℂ} {v : V}
    (hv : v ∈ End.eigenspace (a.ρ φ) α) :
    a.N v ∈ End.eigenspace (a.ρ φ) (((normV w : ℕ) : ℂ) * α) := by sorry
