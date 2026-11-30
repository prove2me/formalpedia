-- Prove2me | Theorems.hex_b8.hex_0d.Thm_PositivityTheory_Xgn_TensorDomain_isDomain_tensor_of_closure
-- name    : PositivityTheory.Xgn.TensorDomain.isDomain_tensor_of_closure
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:51:52.638963+00:00
-- url     : https://prove2.me/theorems/b80d4274-dddf-4bbd-aaf4-62861e54fdfe
-- title:
--   Tensor Domain: is Domain tensor of closure
-- statement:
--   The Tensor Domain construction uses the is Domain tensor of closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/TensorAlgebraicallyClosedDomain.lean#L114-L128

import Mathlib
import Definitions.hex_6c.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TensorAlgebraicallyClosedDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TensorDomain
open Polynomial
open scoped IntermediateField

theorem PositivityTheory.Xgn.TensorDomain.isDomain_tensor_of_closure (k Ω S : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    [IsDomain (Ω ⊗[k] S)] (F : Type) [Field F] [Algebra k F] : IsDomain (F ⊗[k] S) := by sorry
