-- Prove2me | Theorems.hex_95.hex_21.Thm_Formalism_L2_SG_Pf_Tau_reductionTau_of
-- name    : Formalism.L2.SG.Pf.Tau.reductionTau_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:43:50.792648+00:00
-- url     : https://prove2.me/theorems/952141a4-6eff-575d-8e3d-766095d3d6bc
-- title:
--   Tau: reduction Tau of
-- statement:
--   The Tau construction uses the reduction Tau of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/ReductionTauOf.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/ReductionTauOf.lean#L13-L30

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_67.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_ReductionTauOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix Filter Topology
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

theorem Formalism.L2.SG.Pf.Tau.reductionTau_of (h3 : SubmoduleExists) (h6 : SizesLocallyComparable) (h7 : InfimumContinuousFamily)
    (h8 : MinkowskiSubmodule) (h9 : LatticeVectorsBoundedBelow) (h10 : HeightsPositive) : ReductionTau := by sorry
