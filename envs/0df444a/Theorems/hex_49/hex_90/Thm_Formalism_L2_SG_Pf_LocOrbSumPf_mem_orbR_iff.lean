-- Prove2me | Theorems.hex_49.hex_90.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mem_orbR_iff
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.mem_orbR_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:04.217672+00:00
-- url     : https://prove2.me/theorems/4990f469-b0b8-552c-b4a4-749af6007bb9
-- title:
--   Loc Orb Sum Pf: mem orb R iff
-- statement:
--   The Loc Orb Sum Pf construction uses the mem orb R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L131-L140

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.mem_orbR_iff (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (Y Z : MatP D p) :
    Z ∈ orbR (M p) (Y + shM δ T T' p w) ↔ Z - shM δ T T' p w ∈ kkOrb M p Y := by sorry
