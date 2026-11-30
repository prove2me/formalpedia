-- Prove2me | Theorems.hex_65.hex_74.Thm_PositivityTheory_Xgn_exists_prime_dim_one_avoiding
-- name    : PositivityTheory.Xgn.exists_prime_dim_one_avoiding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:16.256532+00:00
-- url     : https://prove2.me/theorems/657420fb-a7b8-4114-aa00-71abff68ffec
-- title:
--   Xgn: exists prime dim one avoiding
-- statement:
--   The Xgn construction uses the exists prime dim one avoiding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPrimeDimOneAvoiding.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ExistsPrimeDimOneAvoiding.lean#L85-L92

import Mathlib
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.Xgn.exists_prime_dim_one_avoiding : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (f : A), f ≠ 0 → ¬ IsField A → ∃ P : Ideal A, P.IsPrime ∧ f ∉ P ∧ ringKrullDim (A ⧸ P) = 1 := by sorry
