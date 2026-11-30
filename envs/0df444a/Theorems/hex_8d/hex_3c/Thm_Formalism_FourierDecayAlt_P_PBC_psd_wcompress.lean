-- Prove2me | Theorems.hex_8d.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBC_psd_wcompress
-- name    : Formalism.FourierDecayAlt.P.PBC.psd_wcompress
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:25:09.147787+00:00
-- url     : https://prove2.me/theorems/8d3c5939-b975-5702-ba2b-1cd6d2afcf13
-- title:
--   PBC: psd wcompress
-- statement:
--   The PBC construction uses the psd wcompress property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCKer.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCKer.lean#L21-L43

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

theorem Formalism.FourierDecayAlt.P.PBC.psd_wcompress {Z J : Type} [Fintype J] (P : Finset Z) (H : Z → Z → ℂ) (hH : TB.PSDOn P H)
    (Y : J → Finset Z) (a : J → Z → ℂ) (hY : ∀ j, Y j ⊆ P) :
    Matrix.PosSemidef (Matrix.of fun j k : J =>
      ∑ z ∈ Y j, ∑ z' ∈ Y k, star (a j z) * H z z' * a k z') := by sorry
