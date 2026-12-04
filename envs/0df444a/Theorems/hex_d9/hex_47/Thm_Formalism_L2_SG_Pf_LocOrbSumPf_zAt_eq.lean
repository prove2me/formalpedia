-- Prove2me | Theorems.hex_d9.hex_47.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_zAt_eq
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.zAt_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:14:24.428513+00:00
-- url     : https://prove2.me/theorems/d947cdbc-7f7d-501e-9f85-094ddf096e67
-- title:
--   Loc Orb Sum Pf: z At eq
-- statement:
--   The Loc Orb Sum Pf construction uses the z At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L142-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L142-L147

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.zAt_eq {δ : ∀ p : PlF D, (D.s.atP p).Fp} {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)}
    {a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)} (hmat : a.mat = modMat δ T T' p w + shM δ T T' p w)
    (xy : (Loc.IL (D.R.rS + 1) → (D.s.atP p).Ep) × (Loc.IN a → (D.s.atP p).Ep)) :
    zAt a xy = Loc.uLow xy.1 * modMat δ T T' p w * Loc.uUp a xy.2 + shM δ T T' p w := by sorry
