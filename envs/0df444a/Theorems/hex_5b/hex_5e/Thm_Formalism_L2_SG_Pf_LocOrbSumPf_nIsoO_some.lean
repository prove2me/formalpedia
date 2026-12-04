-- Prove2me | Theorems.hex_5b.hex_5e.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_nIsoO_some
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.nIsoO_some
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:34.968491+00:00
-- url     : https://prove2.me/theorems/5b5ebae5-6867-5324-af75-170cdc1f25be
-- title:
--   Loc Orb Sum Pf: n Iso O some
-- statement:
--   The Loc Orb Sum Pf construction uses the n Iso O some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L45-L58

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocOrbSumPf.nIsoO_some (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
    (c : (M p).Cls D.R.rS) (o : Option ((M p).Cls D.R.rS)) :
    nIsoO M p (some c) o = if o = some c then (M p).nAut c else 0 := by sorry
