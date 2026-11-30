-- Prove2me | Theorems.hex_98.hex_84.Thm_DiscreteGroups_sglob_DzType_isClosed_unipB
-- name    : DiscreteGroups.sglob.DzType.isClosed_unipB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:08:35.850626+00:00
-- url     : https://prove2.me/theorems/98847f74-6458-4ca8-a170-01bb8cf15a88
-- title:
--   Dz Type: is Closed unip B
-- statement:
--   The Dz Type construction uses the is Closed unip B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenCpt.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenCpt.lean#L41-L54

import Mathlib
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}

theorem DiscreteGroups.sglob.DzType.isClosed_unipB : IsClosed (unipB k (Fin m) : Set (GL (Fin m) k)) := by sorry
