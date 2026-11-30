-- Prove2me | Theorems.hex_85.hex_77.Thm_PositivityTheory_Xgn_MonogenicSeparating_ex_idem
-- name    : PositivityTheory.Xgn.MonogenicSeparating.ex_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:38:10.495482+00:00
-- url     : https://prove2.me/theorems/8577fd90-bac9-5239-8545-7c6edf304d54
-- title:
--   Monogenic Separating: ex idem
-- statement:
--   The Monogenic Separating construction uses the ex idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L349-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsMonogenicSeparating.lean#L349-L402

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct

theorem PositivityTheory.Xgn.MonogenicSeparating.ex_idem {O V ι : Type} [CommRing O] [CommRing V] [IsLocalRing V] [Fintype ι]
    (e : ι → (O →+* V)) (σ : ι) (T : Subalgebra V (ι → V)) (hT : ∀ a, (fun s => e s a) ∈ T) :
    ∃ u ∈ T, (∀ s, (∀ a, ¬ IsUnit (e s a - e σ a)) → u s = 1) ∧
      ∀ s, (∃ a, IsUnit (e s a - e σ a)) → u s = 0 := by sorry
