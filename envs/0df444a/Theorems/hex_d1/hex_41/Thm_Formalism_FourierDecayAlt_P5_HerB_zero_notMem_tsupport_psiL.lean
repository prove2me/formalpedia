-- Prove2me | Theorems.hex_d1.hex_41.Thm_Formalism_FourierDecayAlt_P5_HerB_zero_notMem_tsupport_psiL
-- name    : Formalism.FourierDecayAlt.P5.HerB.zero_notMem_tsupport_psiL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:54:58.165597+00:00
-- url     : https://prove2.me/theorems/d141dadd-5655-50b5-a708-b16ca9605c7b
-- title:
--   Her B: zero not Mem tsupport psi L
-- statement:
--   The Her B construction uses the zero not Mem tsupport psi L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean#L103-L107

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.zero_notMem_tsupport_psiL (n : ℕ) : (0 : ℂ) ∉ tsupport (psiL n) := by sorry
