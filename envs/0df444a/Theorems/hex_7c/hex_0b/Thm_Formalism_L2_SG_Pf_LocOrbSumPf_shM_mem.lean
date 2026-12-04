-- Prove2me | Theorems.hex_7c.hex_0b.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_shM_mem
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.shM_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:26.662898+00:00
-- url     : https://prove2.me/theorems/7c0b7640-1e3a-56df-bb24-bf98715f684e
-- title:
--   Loc Orb Sum Pf: sh M mem
-- statement:
--   The Loc Orb Sum Pf construction uses the sh M mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L120-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L120-L129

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.shM_mem (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (i j : Fin (D.R.rS + 1)) :
    shM δ T T' p w i j ∈ (M p).R := by sorry
