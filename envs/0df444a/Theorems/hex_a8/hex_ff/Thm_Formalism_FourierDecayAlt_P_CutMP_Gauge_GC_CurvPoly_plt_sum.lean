-- Prove2me | Theorems.hex_a8.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_plt_sum
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.plt_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:47.007071+00:00
-- url     : https://prove2.me/theorems/a8ffe567-e244-583a-82b3-a354c34c2755
-- title:
--   Curv Poly: plt sum
-- statement:
--   The Curv Poly construction uses the plt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L58-L66

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.plt_sum {ι : Type} {N : ℕ} (t : Finset ι) {f : ι → ℂ → R} (h : ∀ i ∈ t, PLT N (f i)) :
    PLT N (fun s => ∑ i ∈ t, f i s) := by sorry
