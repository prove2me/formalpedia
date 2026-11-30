-- Prove2me | Theorems.hex_95.hex_a3.Thm_CrystallineSemistableComparison_Onto_onto_la
-- name    : CrystallineSemistableComparison.Onto.onto_la
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:48.834308+00:00
-- url     : https://prove2.me/theorems/95a386c3-3f54-4c53-8db8-3e1d679a2736
-- title:
--   Onto: onto la
-- statement:
--   The Onto construction uses the onto la property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoLA.lean#L7-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/OntoLA.lean#L7-L54

import Mathlib
import Definitions.hex_98.hex_91.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped BigOperators

theorem CrystallineSemistableComparison.Onto.onto_la {k0 L V J : Type*} [Field k0] [Field L] [AddCommGroup V] [Module k0 V]
    [FiniteDimensional k0 V] (F : J → V → L)
    (hInj : ∀ {k : ℕ} (b : Module.Basis (Fin k) k0 V) (z : Fin k → L),
      (∀ j, ∑ i, z i * F j (b i) = 0) → z = 0)
    {m : ℕ} (u : Fin m → V) (hu : LinearIndependent k0 u) (t : Fin m → L) :
    ∃ (S : Finset J) (c : J → L), ∀ s, ∑ j ∈ S, c j * F j (u s) = t s := by sorry
