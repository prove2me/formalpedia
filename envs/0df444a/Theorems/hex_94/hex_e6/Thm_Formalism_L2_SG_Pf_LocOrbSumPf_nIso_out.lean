-- Prove2me | Theorems.hex_94.hex_e6.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_nIso_out
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.nIso_out
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:15:47.509596+00:00
-- url     : https://prove2.me/theorems/94e6a9f1-bf3d-5288-ad88-06f9cbf1f30e
-- title:
--   Loc Orb Sum Pf: n Iso out
-- statement:
--   The Loc Orb Sum Pf construction uses the n Iso out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L26-L37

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem Formalism.L2.SG.Pf.LocOrbSumPf.nIso_out (M : Loc.Model F E) {m : ℕ} (X : M.Mat (m + 1)) (c : M.Cls m) :
    M.nIso X (Quotient.out c) = if Quotient.mk (M.isoSetoid m) X = c then M.nAut c else 0 := by sorry
