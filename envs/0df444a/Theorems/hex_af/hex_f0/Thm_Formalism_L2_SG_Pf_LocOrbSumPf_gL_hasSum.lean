-- Prove2me | Theorems.hex_af.hex_f0.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_gL_hasSum
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.gL_hasSum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:43.776163+00:00
-- url     : https://prove2.me/theorems/aff05b89-e5d7-57b7-ab31-d693a9690cc7
-- title:
--   Loc Orb Sum Pf: g L has Sum
-- statement:
--   The Loc Orb Sum Pf construction uses the g L has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L309-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L309-L323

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.gL_hasSum (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (c : (M p).Cls D.R.rS) (hN : (M p).nAut c ≠ 0)
    (hf : HasSum (fL M δ T T' p w (some c)) (BBtop M δ T T' p w (some c)) ∧
      Summable (fun O => ‖fL M δ T T' p w (some c) O‖)) :
    HasSum (gL M δ T T' p w (some c)) (BBtop M δ T T' p w (some c) / Pf.autP M p (some c)) ∧
      Summable (fun O => ‖gL M δ T T' p w (some c) O‖) := by sorry
