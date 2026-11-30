-- Prove2me | Theorems.hex_8a.hex_ad.Thm_P2M_Formalism_FourierDecayAlt_P_big_cell_vanishing_of_commute__266cd2982839
-- name    : P2M_Formalism_FourierDecayAlt_P_big_cell_vanishing_of_commute__266cd2982839
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:55:41.167978+00:00
-- url     : https://prove2.me/theorems/8aad078a-0140-4bed-b861-59e157ed9b1d
-- title:
--   P2 M Formalism Fourier Decay Alt P big cell vanishing of commute  266cd2982839: P2 M Formalism Fourier Decay Alt P big cell vanishing of commute  266cd2982839
-- statement:
--   The P2 M Formalism Fourier Decay Alt P big cell vanishing of commute  266cd2982839 construction uses the P2 M Formalism Fourier Decay Alt P big cell vanishing of commute  266cd2982839 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BigCellVanishingOfCommute.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BigCellVanishingOfCommute.lean#L151-L158

import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Mathlib.Topology.Algebra.MvPolynomial
import Definitions.hex_ff.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellVanishingOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open DifferentialOperatorClasses

theorem P2M_Formalism_FourierDecayAlt_P_big_cell_vanishing_of_commute__266cd2982839 : C6.BigCellVanishingOfCommute := by sorry

alias «Formalism».«FourierDecayAlt».«P».«big_cell_vanishing_of_commute'» := P2M_Formalism_FourierDecayAlt_P_big_cell_vanishing_of_commute__266cd2982839
