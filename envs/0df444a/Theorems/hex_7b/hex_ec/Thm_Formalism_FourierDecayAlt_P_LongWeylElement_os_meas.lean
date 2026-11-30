-- Prove2me | Theorems.hex_7b.hex_ec.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_os_meas
-- name    : Formalism.FourierDecayAlt.P.LongWeylElement.os_meas
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T16:03:06.390303+00:00
-- url     : https://prove2.me/theorems/7becb250-14e1-4c7e-8e46-2ebc32a63c08
-- title:
--   Long Weyl Element: os meas
-- statement:
--   The Long Weyl Element construction uses the os meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L806-L810
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L806-L810

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement
variable {k r r' : ℕ}

theorem Formalism.FourierDecayAlt.P.LongWeylElement.os_meas {α : Type*} [MeasurableSpace α] {X X' : α → HPar k r'} {C : α → ℂ} {Gm : α → Mt k r'}
    (hX : Measurable X) (hC : Measurable C) (hG : Measurable Gm) (hX' : Measurable X') :
    Measurable (β := Mt k (1 + r')) (fun t => oneStep k r' (X t) (C t) (Matrix.of (Gm t)) (X' t)) := by sorry
