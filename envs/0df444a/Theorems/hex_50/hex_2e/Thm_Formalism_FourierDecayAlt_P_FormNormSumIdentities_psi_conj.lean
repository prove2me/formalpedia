-- Prove2me | Theorems.hex_50.hex_2e.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_psi_conj
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.psi_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:05:47.044311+00:00
-- url     : https://prove2.me/theorems/502ee72d-d6fe-579b-af7d-42c6064d1098
-- title:
--   Form Norm Sum Identities: psi conj
-- statement:
--   The Form Norm Sum Identities construction uses the psi conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L80-L85

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
import Theorems.hex_49.hex_7d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_psi_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.psi_conj (β w : ℂ) : conj (G.psi β w) = G.psi β (-w) := by sorry
