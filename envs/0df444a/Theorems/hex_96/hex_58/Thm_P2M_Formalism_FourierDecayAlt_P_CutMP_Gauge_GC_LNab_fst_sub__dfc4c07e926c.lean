-- Prove2me | Theorems.hex_96.hex_58.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sub__dfc4c07e926c
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sub__dfc4c07e926c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:36.746271+00:00
-- url     : https://prove2.me/theorems/96580e05-99cc-5e0b-9c91-8b96e652e750
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sub  dfc4c07e926c: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sub  dfc4c07e926c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sub  dfc4c07e926c construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sub  dfc4c07e926c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L133-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L133-L133

import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Definitions.hex_67.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNablaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sub__dfc4c07e926c (a b : Q.Pr V) : (a - b).1 = a.1 - b.1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«fst_sub'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sub__dfc4c07e926c
