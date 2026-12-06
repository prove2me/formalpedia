-- Prove2me | Theorems.hex_4c.hex_b4.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_mem_KD
-- name    : Formalism.L2.SG.Pf.ProdEP2Uni.mem_KD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:30.975791+00:00
-- url     : https://prove2.me/theorems/4cb4f728-2ed8-5ff0-959e-4fa3e82b15f0
-- title:
--   Prod EP2 Uni: mem KD
-- statement:
--   The Prod EP2 Uni construction uses the mem KD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsCompactIntLowSet.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsCompactIntLowSet.lean#L64-L70

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.SG.Pf.ProdEP2Uni.mem_KD {a : (D.s.atP p).Fp} (ha : a ≠ 0) {x : GG p} : x ∈ KD M a ha ↔
    TieN.IntLow (M p) (dg (algebraMap _ _ a) * ((x.1 : GLp p) : MP p) * dg (algebraMap _ _ a⁻¹)) ∧
    TieN.IntUp (M p) (dg (algebraMap _ _ a⁻¹) * ((x.2.unop : GLp p) : MP p) * dg (algebraMap _ _ a)) := by sorry
