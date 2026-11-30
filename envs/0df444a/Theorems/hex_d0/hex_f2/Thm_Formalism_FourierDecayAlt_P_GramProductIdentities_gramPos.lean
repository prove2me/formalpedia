-- Prove2me | Theorems.hex_d0.hex_f2.Thm_Formalism_FourierDecayAlt_P_GramProductIdentities_gramPos
-- name    : Formalism.FourierDecayAlt.P.GramProductIdentities.gramPos
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:05:53.711164+00:00
-- url     : https://prove2.me/theorems/d0f2f3cb-e1bc-4170-ae87-abd2de76bed2
-- title:
--   Gram Product Identities: gram Pos
-- statement:
--   The Gram Product Identities construction uses the gram Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GramProductIdentities.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GramProductIdentities.lean#L108-L112

import Definitions.hex_02.hex_b9.Def_Formalism_HermitianCurvature_PositionExpansionTopCoefficients
import Definitions.hex_e6.hex_99.Def_Lemmata_HermitianSesquilinear_ConjEqOfNonnegReal
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GramProductIdentities
open Finset Formalism.FourierDecayAlt.FormPairingAction Formalism.FourierDecayAlt.Wd
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem Formalism.FourierDecayAlt.P.GramProductIdentities.gramPos : GramPos := by sorry
