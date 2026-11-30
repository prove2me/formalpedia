-- Prove2me | Theorems.hex_6d.hex_c4.Thm_PositivityTheory_UnitarySelfGeneration_free_semilocal
-- name    : PositivityTheory.UnitarySelfGeneration.free_semilocal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:20.309284+00:00
-- url     : https://prove2.me/theorems/6dc43446-9a99-4eec-8b4a-75a049dada08
-- title:
--   Unitary Self Generation: free semilocal
-- statement:
--   The Unitary Self Generation construction uses the free semilocal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGFree.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGFree.lean#L8-L19

import Mathlib
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem PositivityTheory.UnitarySelfGeneration.free_semilocal (A R : Type) [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R] [Module.Finite A R] :
    Finite (MaximalSpectrum R) := by sorry
