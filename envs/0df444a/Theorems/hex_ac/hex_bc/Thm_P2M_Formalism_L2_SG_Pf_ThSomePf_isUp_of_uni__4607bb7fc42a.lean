-- Prove2me | Theorems.hex_ac.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_ThSomePf_isUp_of_uni__4607bb7fc42a
-- name    : P2M_Formalism_L2_SG_Pf_ThSomePf_isUp_of_uni__4607bb7fc42a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:46.410287+00:00
-- url     : https://prove2.me/theorems/acbc5656-f63a-5d77-929c-71162e70c34f
-- title:
--   P2 M Formalism L2 SG Pf Th Some Pf is Up of uni  4607bb7fc42a: P2 M Formalism L2 SG Pf Th Some Pf is Up of uni  4607bb7fc42a
-- statement:
--   The P2 M Formalism L2 SG Pf Th Some Pf is Up of uni  4607bb7fc42a construction uses the P2 M Formalism L2 SG Pf Th Some Pf is Up of uni  4607bb7fc42a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L674-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L674-L675

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThSomePf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem P2M_Formalism_L2_SG_Pf_ThSomePf_isUp_of_uni__4607bb7fc42a {K : Type} [CommRing K] {n : ℕ} {U : Matrix (Fin n) (Fin n) K} (h : IsUpUni U) : IsUp U := by sorry

alias «Formalism».«L2».«SG».«Pf».«ThSomePf».«isUp_of_uni'» := P2M_Formalism_L2_SG_Pf_ThSomePf_isUp_of_uni__4607bb7fc42a
