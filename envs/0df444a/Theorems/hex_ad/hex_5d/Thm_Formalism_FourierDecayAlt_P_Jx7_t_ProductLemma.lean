-- Prove2me | Theorems.hex_ad.hex_5d.Thm_Formalism_FourierDecayAlt_P_Jx7_t_ProductLemma
-- name    : Formalism.FourierDecayAlt.P.Jx7.t_ProductLemma
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:17:20.332034+00:00
-- url     : https://prove2.me/theorems/ad5db0e4-f1c1-4a22-9124-a9c0b9880e25
-- title:
--   Jx7: t Product Lemma
-- statement:
--   The Jx7 construction uses the t Product Lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JointInstanceTheoremA.lean#L741-L824
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JointInstanceTheoremA.lean#L741-L824

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_08.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JointInstanceTheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Jx7
open scoped ComplexOrder ComplexConjugate Matrix

theorem Formalism.FourierDecayAlt.P.Jx7.t_ProductLemma (hS : SchurProduct) (hD : ProductDomination) : ProductLemma := by sorry
