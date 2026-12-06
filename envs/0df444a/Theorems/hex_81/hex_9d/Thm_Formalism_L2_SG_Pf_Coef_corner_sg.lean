-- Prove2me | Theorems.hex_81.hex_9d.Thm_Formalism_L2_SG_Pf_Coef_corner_sg
-- name    : Formalism.L2.SG.Pf.Coef.corner_sg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:14:05.87505+00:00
-- url     : https://prove2.me/theorems/819d65bb-1204-59c6-a600-991f5305a773
-- title:
--   Coef: corner sg
-- statement:
--   The Coef construction uses the corner sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseG.lean#L16-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseG.lean#L16-L87

import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_f6.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseG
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
variable {K : Type} [Field K] {n : ℕ}

theorem Formalism.L2.SG.Pf.Coef.corner_sg (σ : Fin (n + 1) → Fin (n + 1)) (hσ : ∀ a, σ (σ a) = a)
    {L U M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLo L) (hU : IsUp U)
    (hM : ∀ a b, b ≠ σ a → M a b = 0) (c : K) (hu : σ (Fin.last n) ≠ Fin.last n → M (Fin.last n) (σ (Fin.last n)) ≠ 0) :
    ∃ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsUp U' ∧
      L * M * U - c • Ecorner n = L * (M - (if σ (Fin.last n) = Fin.last n then c else 0) • Ecorner n) * U' ∧
      Formalism.DoubleCosetMeasures.sUp U' = Formalism.DoubleCosetMeasures.sUp U -
        (if σ (Fin.last n) ≠ Fin.last n ∧ (σ (Fin.last n)).val + 1 = n then c / M (Fin.last n) (σ (Fin.last n)) else 0) := by sorry
