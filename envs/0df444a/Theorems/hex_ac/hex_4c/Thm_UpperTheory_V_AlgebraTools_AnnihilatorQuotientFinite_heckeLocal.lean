-- Prove2me | Theorems.hex_ac.hex_4c.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_heckeLocal
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.heckeLocal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:43.473737+00:00
-- url     : https://prove2.me/theorems/ac4c9a2e-8a47-4995-9148-88c696df5dcd
-- title:
--   Annihilator Quotient Finite: hecke Local
-- statement:
--   The Annihilator Quotient Finite construction uses the hecke Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/HeckeLocal.lean#L66-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/HeckeLocal.lean#L66-L165

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_48.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_LocFree
import Definitions.hex_09.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FinMax
import Definitions.hex_4a.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_FinCompl
import Definitions.hex_ef.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_CofinalCompl
import Definitions.hex_eb.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Hi

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.heckeLocal :
    ∀ (A M ι : Type) [CommRing A] [IsCNL A] [AddCommGroup M] [Module A M] (Y : Submodule A M) [Module.Finite A Y] (op : ι → Module.End A M) (a : ι → A), CommOn Y op → locPart Y op a ≠ ⊥ → ∀ (T : Type) [CommRing T] [Algebra A T] (j : T →ₐ[A] Module.End A (locPart Y op a)), Function.Injective j → j.range = heckeAlg (locPart Y op a) op → ∃ _ : IsCNL T, Module.Finite A T ∧ IsLocalHom (algebraMap A T) ∧ (∀ s : T, ∃ c : A, s - algebraMap A T c ∈ maximalIdeal T) ∧ (∀ i s, Restr (j s) (op i) → s - algebraMap A T (a i) ∈ maximalIdeal T) ∧ ∀ c : A, (∀ y ∈ Y, c • y = 0 → y = 0) → algebraMap A T c ∈ nonZeroDivisors T := by sorry
