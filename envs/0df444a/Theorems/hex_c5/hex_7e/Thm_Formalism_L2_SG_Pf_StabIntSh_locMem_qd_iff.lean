-- Prove2me | Theorems.hex_c5.hex_7e.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_qd_iff
-- name    : Formalism.L2.SG.Pf.StabIntSh.locMem_qd_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:08:48.176993+00:00
-- url     : https://prove2.me/theorems/c57e9356-5b50-5370-965b-0e33dc884c47
-- title:
--   Stab Int Sh: loc Mem qd iff
-- statement:
--   The Stab Int Sh construction uses the loc Mem qd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfQ.lean#L64-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfQ.lean#L64-L86

import Mathlib
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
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
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)

theorem Formalism.L2.SG.Pf.StabIntSh.locMem_qd_iff (k : ℕ) (z : D.host.E) :
    LocMem D p (qdPow D k) z ↔ LocMem D p (ddPow D k) (z / ((gS D : ℕ) : D.host.E)) := by sorry
