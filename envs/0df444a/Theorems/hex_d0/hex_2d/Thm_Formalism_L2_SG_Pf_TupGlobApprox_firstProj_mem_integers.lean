-- Prove2me | Theorems.hex_d0.hex_2d.Thm_Formalism_L2_SG_Pf_TupGlobApprox_firstProj_mem_integers
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.firstProj_mem_integers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:07:28.106993+00:00
-- url     : https://prove2.me/theorems/d02d6211-6c74-51c9-b3cc-7ad78e314027
-- title:
--   Tup Glob Approx: first Proj mem integers
-- statement:
--   The Tup Glob Approx construction uses the first Proj mem integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/P2MemZ2OfMemZ2.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/P2MemZ2OfMemZ2.lean#L36-L41

import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsLoOfIntLow
import Definitions.hex_4a.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_P2MemZ2OfMemZ2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount ValuativeRel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.TupGlob
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)

theorem Formalism.L2.SG.Pf.TupGlobApprox.firstProj_mem_integers (p : PlF D) (e : (D.s.atP p).Ep ≃ₐ[(D.s.atP p).Fp] (D.s.atP p).Fp × (D.s.atP p).Fp)
    {y : (D.s.atP p).Ep} (hy : y ∈ (D.s.atP p).O) : p1 e y ∈ 𝒪[(D.s.atP p).Fp] := by sorry
