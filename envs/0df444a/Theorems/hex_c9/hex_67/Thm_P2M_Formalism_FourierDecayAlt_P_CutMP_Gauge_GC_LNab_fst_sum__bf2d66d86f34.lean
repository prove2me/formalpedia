-- Prove2me | Theorems.hex_c9.hex_67.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sum__bf2d66d86f34
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sum__bf2d66d86f34
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:39:43.433232+00:00
-- url     : https://prove2.me/theorems/c96798c6-e7b4-55f2-a426-02347a810107
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sum  bf2d66d86f34: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sum  bf2d66d86f34
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sum  bf2d66d86f34 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst sum  bf2d66d86f34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L139-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L139-L142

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sum__bf2d66d86f34 {ι : Type*} (s : Finset ι) (f : ι → Q.Pr V) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«fst_sum'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_sum__bf2d66d86f34
