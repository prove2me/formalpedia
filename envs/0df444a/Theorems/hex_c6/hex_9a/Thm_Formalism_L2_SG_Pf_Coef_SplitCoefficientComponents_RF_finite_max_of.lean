-- Prove2me | Theorems.hex_c6.hex_9a.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_RF_finite_max_of
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF.finite_max_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:56:21.947108+00:00
-- url     : https://prove2.me/theorems/c69a27d3-18f0-5285-999a-88620a1a3b9d
-- title:
--   RF: finite max of
-- statement:
--   The RF construction uses the finite max of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftFin.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftFin.lean#L13-L23

import Mathlib
import Definitions.hex_96.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftM
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel PI.IntegralDiscriminantMembership

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.RF.finite_max_of {R : Type*} [CommRing R] (c : R) (hc : ∀ m : Ideal R, m.IsMaximal → c ∈ m)
    (hfin : Finite (R ⧸ Ideal.span {c})) : {m : Ideal R | m.IsMaximal}.Finite := by sorry
