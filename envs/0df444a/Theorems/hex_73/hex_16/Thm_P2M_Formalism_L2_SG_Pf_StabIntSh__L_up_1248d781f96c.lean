-- Prove2me | Theorems.hex_73.hex_16.Thm_P2M_Formalism_L2_SG_Pf_StabIntSh__L_up_1248d781f96c
-- name    : P2M_Formalism_L2_SG_Pf_StabIntSh__L_up_1248d781f96c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:20.798716+00:00
-- url     : https://prove2.me/theorems/73162e20-1890-5b3a-b89c-ebba4f693545
-- title:
--   P2 M Formalism L2 SG Pf Stab Int Sh  L up 1248d781f96c: P2 M Formalism L2 SG Pf Stab Int Sh  L up 1248d781f96c
-- statement:
--   The P2 M Formalism L2 SG Pf Stab Int Sh  L up 1248d781f96c construction uses the P2 M Formalism L2 SG Pf Stab Int Sh  L up 1248d781f96c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfL.lean#L160-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfL.lean#L160-L170

import Mathlib
import Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
include δ M hA

theorem P2M_Formalism_L2_SG_Pf_StabIntSh__L_up_1248d781f96c (b : MatR D) (i j : Fin (D.R.rS + 1)) (hij : i < j) :
    StabShape.ρL (D.s.atP p).ιE (frFac δ p) b i j = cc δ p ^ (j.val - i.val) * (D.s.atP p).ιE (bt D b i j) := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabIntSh».«ρL_up» := P2M_Formalism_L2_SG_Pf_StabIntSh__L_up_1248d781f96c
