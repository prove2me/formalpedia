-- Prove2me | Theorems.hex_c8.hex_8a.Thm_Formalism_L2_G_hermitian_setting_level_zero
-- name    : Formalism.L2.G.hermitian_setting_level_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:11.343449+00:00
-- url     : https://prove2.me/theorems/c88a9c75-e724-59b6-9479-9de99f37e61b
-- title:
--   G: hermitian setting level zero
-- statement:
--   The G construction uses the hermitian setting level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieTrH.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieTrH.lean#L43-L43

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_24.hex_2c.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrH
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
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
  (g' : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) → GAtP (D.what₂.places.resChar w))
  (hd' : ∀ u w h, (g' u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
open Formalism.L2.Herm

theorem Formalism.L2.G.hermitian_setting_level_zero (H : HermTied D) : (hermSet D g' hd' H).lev0 = H.lev0 := by sorry
