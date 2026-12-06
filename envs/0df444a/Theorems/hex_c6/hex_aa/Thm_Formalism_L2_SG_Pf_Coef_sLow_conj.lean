-- Prove2me | Theorems.hex_c6.hex_aa.Thm_Formalism_L2_SG_Pf_Coef_sLow_conj
-- name    : Formalism.L2.SG.Pf.Coef.sLow_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:06:29.110595+00:00
-- url     : https://prove2.me/theorems/c6aa11db-426c-5c98-8a0a-4d3549d2860c
-- title:
--   Coef: s Low conj
-- statement:
--   The Coef construction uses the s Low conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseL.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseL.lean#L67-L76

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Theorems.hex_2c.hex_97.Thm_Formalism_L2_SG_Pf_LocOrbCut_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.LocOrbSumPf Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [CommRing K] {n : ℕ}

theorem Formalism.L2.SG.Pf.Coef.sLow_conj (A : Matrix (Fin n) (Fin n) K) (d d' : Fin n → K) (c : K)
    (hc : ∀ (j : Fin n) (h : j.val + 1 < n), d ⟨j.val + 1, h⟩ * d' j = c) :
    Formalism.DoubleCosetMeasures.sLow (Matrix.diagonal d * A * Matrix.diagonal d') = c * Formalism.DoubleCosetMeasures.sLow A := by sorry
