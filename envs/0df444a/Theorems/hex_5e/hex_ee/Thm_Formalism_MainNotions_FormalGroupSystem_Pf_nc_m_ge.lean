-- Prove2me | Theorems.hex_5e.hex_ee.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_m_ge
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_m_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:28:53.038351+00:00
-- url     : https://prove2.me/theorems/5eee9258-cd89-4877-ab88-efe13336dc00
-- title:
--   Pf: nc m ge
-- statement:
--   The Pf construction uses the nc m ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcCGNonneg.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcCGNonneg.lean#L11-L15

import Definitions.hex_0b.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo
import Definitions.hex_e2.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcCGNonneg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_m_ge (hT : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : 2 ≤ (D.gat u w hg).P.m := by sorry
