-- Prove2me | Theorems.hex_64.hex_ac.Thm_Formalism_FourierDecayAlt_P_PBC_sum_sub_weight
-- name    : Formalism.FourierDecayAlt.P.PBC.sum_sub_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:24.243484+00:00
-- url     : https://prove2.me/theorems/64ac18b3-e22b-5977-b951-e146ffbe7649
-- title:
--   PBC: sum sub weight
-- statement:
--   The PBC construction uses the sum sub weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCKer.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCKer.lean#L14-L19

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_39.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleWordMemBoundedLetterLists
import Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBC.sum_sub_weight {Z J : Type} (P : Finset Z) (Y : J → Finset Z) (hY : ∀ j, Y j ⊆ P) (a : J → Z → ℂ)
    (j : J) (g : Z → ℂ) :
    ∑ p : P, (if (p : Z) ∈ Y j then a j p else 0) * g p = ∑ z ∈ Y j, a j z * g z := by sorry
