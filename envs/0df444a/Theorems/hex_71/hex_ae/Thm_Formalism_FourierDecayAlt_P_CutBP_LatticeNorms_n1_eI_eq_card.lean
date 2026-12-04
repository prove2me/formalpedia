-- Prove2me | Theorems.hex_71.hex_ae.Thm_Formalism_FourierDecayAlt_P_CutBP_LatticeNorms_n1_eI_eq_card
-- name    : Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.n1_eI_eq_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:06:13.672598+00:00
-- url     : https://prove2.me/theorems/71ae6dcf-8f17-5240-b910-7b6f570bab5a
-- title:
--   Lattice Norms: n1 e I eq card
-- statement:
--   The Lattice Norms construction uses the n1 e I eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormSqUnitNormalizationLe.lean#L41-L47

import Definitions.hex_f8.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellExpansionOfSubadditive
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory Finset
open scoped ENNReal
noncomputable section
open Formalism.FourierDecayAlt.P.CutBP.LatticeNorms

theorem Formalism.FourierDecayAlt.P.CutBP.LatticeNorms.n1_eI_eq_card {n : ℕ} (I : Finset (Fin n)) : N1 (eI I) = I.card := by sorry
