-- Prove2me | Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_BesselDiscreteSeries_thrStar_le
-- name    : Formalism.L2.SG.BesselDiscreteSeries.thrStar_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T17:14:49.292005+00:00
-- url     : https://prove2.me/theorems/bb5bb70a-aad4-5ee2-865d-a53a83f99d04
-- title:
--   Bessel Discrete Series: thr Star le
-- statement:
--   The Bessel Discrete Series construction uses the thr Star le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/DecInfPf.lean#L14-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/BesselDiscreteSeries/DecInfPf.lean#L14-L57

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_DoubleCosetDecomposition
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BesselDiscreteSeries
open Formalism.FourierDecayAlt.ThreeDimData

theorem Formalism.L2.SG.BesselDiscreteSeries.thrStar_le {n : ℕ} (hn : 1 ≤ n) (ε : Fin n → Bool) :
    ReciprocityTheory.ChartRestriction.DS.thrStar ε ≤ 32 * (n : ℝ) ^ 3 := by sorry
