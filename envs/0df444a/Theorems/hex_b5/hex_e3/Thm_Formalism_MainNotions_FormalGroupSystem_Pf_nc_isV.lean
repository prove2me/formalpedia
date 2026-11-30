-- Prove2me | Theorems.hex_b5.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_isV
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_isV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:51:04.837142+00:00
-- url     : https://prove2.me/theorems/b5e3321b-0eae-5535-9160-8b6c1217ee09
-- title:
--   Pf: nc is V
-- statement:
--   The Pf construction uses the nc is V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcIotaInj.lean#L67-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcIotaInj.lean#L67-L92

import Definitions.hex_c5.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcTsumOdd
import Definitions.hex_c7.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcIotaInj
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
variable (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (hT : GatTies D) (hL : Formalism.MainNotions.G.LatTied hT X Y)
  (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  (t0 : Formalism.MainNotions.G.HH D) (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w))
include hL ht0

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_isV (s : Fin ((D.gat u w hg).P.n' (Y.vOf u w hg t0))) :
    Formalism.MainNotions.G.IsV X (D.what₂.places.resChar w) (nc_iota Y u w hg t0 s) ↔ ¬ IsOddPos s := by sorry
