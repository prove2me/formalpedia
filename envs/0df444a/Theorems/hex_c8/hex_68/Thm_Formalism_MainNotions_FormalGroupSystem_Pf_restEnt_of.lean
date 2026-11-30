-- Prove2me | Theorems.hex_c8.hex_68.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restEnt_of
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.restEnt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:26:23.106118+00:00
-- url     : https://prove2.me/theorems/c868ff9f-6d7d-5c09-85bd-8761f9130bc9
-- title:
--   Pf: rest Ent of
-- statement:
--   The Pf construction uses the rest Ent of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestEntOf.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestEntOf.lean#L62-L63

import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.restEnt_of (D : Formalism.BasicNotions.D7) (h2 : PlacewiseLowerBoundEvenShift X Y D) (hB : RestBU X Y D) (hA : admitted D X Y) : EntCondition X Y := by sorry
