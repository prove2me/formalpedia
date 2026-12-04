-- Prove2me | Theorems.hex_52.hex_6a.Thm_Formalism_L2_SG_SpectralTiesReal_STiesR_concTie
-- name    : Formalism.L2.SG.SpectralTiesReal.STiesR.concTie
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:12.472853+00:00
-- url     : https://prove2.me/theorems/526a0f2e-199e-5634-a8ac-8296849f44a2
-- title:
--   STies R: conc Tie
-- statement:
--   The STies R construction uses the conc Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/STiesR.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/STiesR.lean#L36-L40

import Mathlib
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_b9.hex_ef.Def_Formalism_LocalToGlobal_ClassRec
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_ff.hex_4c.Thm_Formalism_L2_SG_SpectralTiesReal_STies_concTie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SpectralTiesReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts}
  {Yd : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl K Yd cX}

theorem Formalism.L2.SG.SpectralTiesReal.STiesR.concTie {R : Formalism.L2.RecT ex} (T : STiesR R) (hF : FinX T.Y) (hK : T.X.LevelSubgroupNormalized)
    (hN : ∀ u, Formalism.L2.SG.PoincareInHH.Cut.NeatKu T.X u T.Y.hK) (hW : Formalism.L2.SG.WuDecay.WuDecay T.X)
    (hph : Integrable T.X.ph (Formalism.L2.SG.ProjRows.muInf T.X.B.I)) (hTF : Formalism.L2.SG.RowsConc.TFrameAt D) :
    Formalism.L2.SG.RowsConc.ConcTie T.X T.Y := by sorry
