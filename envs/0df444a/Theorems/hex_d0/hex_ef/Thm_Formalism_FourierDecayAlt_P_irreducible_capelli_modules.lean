-- Prove2me | Theorems.hex_d0.hex_ef.Thm_Formalism_FourierDecayAlt_P_irreducible_capelli_modules
-- name    : Formalism.FourierDecayAlt.P.irreducible_capelli_modules
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T19:17:07.323943+00:00
-- url     : https://prove2.me/theorems/d0efffbf-aaae-44cf-85d0-c77d92f14e8f
-- title:
--   P: irreducible capelli modules
-- statement:
--   The P construction uses the irreducible capelli modules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IrreducibleCapelliModules.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IrreducibleCapelliModules.lean#L31-L33

import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Definitions.hex_32.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BranchingSystems
import Definitions.hex_c9.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ClosureOperators
import Definitions.hex_16.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightMonotonicity
import Definitions.hex_34.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictBoxOrder
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.irreducible_capelli_modules : Qr.IrredCap := by sorry
