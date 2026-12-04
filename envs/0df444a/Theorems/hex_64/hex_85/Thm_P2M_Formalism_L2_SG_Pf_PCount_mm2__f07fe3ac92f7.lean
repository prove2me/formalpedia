-- Prove2me | Theorems.hex_64.hex_85.Thm_P2M_Formalism_L2_SG_Pf_PCount_mm2__f07fe3ac92f7
-- name    : P2M_Formalism_L2_SG_Pf_PCount_mm2__f07fe3ac92f7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:13:33.477882+00:00
-- url     : https://prove2.me/theorems/648586cb-f356-55a7-a8db-567e0d44bb5c
-- title:
--   P2 M Formalism L2 SG Pf PCount mm2  f07fe3ac92f7: P2 M Formalism L2 SG Pf PCount mm2  f07fe3ac92f7
-- statement:
--   The P2 M Formalism L2 SG Pf PCount mm2  f07fe3ac92f7 construction uses the P2 M Formalism L2 SG Pf PCount mm2  f07fe3ac92f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountLoc.lean#L103-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCountLoc.lean#L103-L137

import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
variable (p : PlF D) (sg : Loc.SplitAt (D.s.atP p).Fp (D.s.atP p).Ep (D.s.atP p).cj (Loc.resChar p))
  (hR : (D.s.atP p).split = some sg) (g : Loc.SplitG (Zd.M p).L) (hM : (Zd.M p).split = some g)
  (hge : g.e = sg.e) (hgq : g.q = sg.q)
include hR hM hge hgq

theorem P2M_Formalism_L2_SG_Pf_PCount_mm2__f07fe3ac92f7 (Tn T'n : ℕ) (w : Point D.host.E (D.R.rS + 1)) :
    (modMat Zd.δ Tn T'n p w).map (p2 sg.e) =
      (-(sg.q : (D.s.atP p).Fp)⁻¹) • (Matrix.diagonal (cf Zd p) * (Sg (D.s.atP p).Fp D.R.rS *
        (ptMat w).map ((p2 sg.e).comp (D.s.atP p).ιE) * Sg (D.s.atP p).Fp D.R.rS) * Matrix.diagonal (cf Zd p)) -
        (if sgF w (Fin.last D.R.rS) = Fin.last D.R.rS then (T'n : (D.s.atP p).Fp) / (sg.q : (D.s.atP p).Fp) else 0) •
          Ecorner D.R.rS := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCount».«mm2'» := P2M_Formalism_L2_SG_Pf_PCount_mm2__f07fe3ac92f7
