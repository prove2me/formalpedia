-- Prove2me | Theorems.hex_a7.hex_c9.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_idxRatio_norm
-- name    : Formalism.L2.SG.Pf.ProdEP2Uni.idxRatio_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:54:15.090396+00:00
-- url     : https://prove2.me/theorems/a7c99939-f94b-5a93-b6da-bd5f1cc3a94b
-- title:
--   Prod EP2 Uni: idx Ratio norm
-- statement:
--   The Prod EP2 Uni construction uses the idx Ratio norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsCompactIntLowSet.lean#L341-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsCompactIntLowSet.lean#L341-L356

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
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
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}

theorem Formalism.L2.SG.Pf.ProdEP2Uni.idxRatio_norm (hRc : IsCompact ((M p).R : Set (D.s.atP p).Ep)) (S' : Subgroup (GG p))
    (hS : IsClosed (S' : Set (GG p))) (c : GG p) (hc1 : IsLoUni ((c.1 : GLp p) : MP p))
    (hc2 : IsUpUni ((c.2.unop : GLp p) : MP p)) (hcS : cj c S' = S') :
    IdxRatio (KP M p ⊓ S') (cj c (KP M p ⊓ S')) = 1 := by sorry
