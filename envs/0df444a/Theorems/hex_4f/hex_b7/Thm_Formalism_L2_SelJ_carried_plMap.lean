-- Prove2me | Theorems.hex_4f.hex_b7.Thm_Formalism_L2_SelJ_carried_plMap
-- name    : Formalism.L2.SelJ.carried_plMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T17:48:35.727613+00:00
-- url     : https://prove2.me/theorems/4fb738a4-7a2a-5193-a83d-f7fa537717f0
-- title:
--   Sel J: carried pl Map
-- statement:
--   The Sel J construction uses the carried pl Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CarriedPlMap.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CarriedPlMap.lean#L37-L41

import Definitions.hex_20.hex_33.Def_Formalism_LocalToGlobal_SelSide
import Definitions.hex_48.hex_ef.Def_Formalism_LocalToGlobal_IndefiniteReal_TrISepWith
import Definitions.hex_b9.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealRec
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Definitions.hex_df.hex_69.Def_Formalism_LocalToGlobal_CarriedPlMap
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl K Y cX}

theorem Formalism.L2.SelJ.carried_plMap {D : D7} {X : Col.Fields} (s : Ker.Seam D X) (P : HeightOneSpectrum (𝓞 X.E)) :
    SelJ.Carried s P (Host.CT.plMap s.iE P) := by sorry
