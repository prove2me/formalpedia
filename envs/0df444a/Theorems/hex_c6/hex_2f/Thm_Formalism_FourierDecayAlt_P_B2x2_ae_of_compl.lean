-- Prove2me | Theorems.hex_c6.hex_2f.Thm_Formalism_FourierDecayAlt_P_B2x2_ae_of_compl
-- name    : Formalism.FourierDecayAlt.P.B2x2.ae_of_compl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T15:56:19.544831+00:00
-- url     : https://prove2.me/theorems/c62ff3ea-09aa-454e-8288-10b9167bc9de
-- title:
--   B2x2: ae of compl
-- statement:
--   The B2x2 construction uses the ae of compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactGroupHaarExists.lean#L532-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactGroupHaarExists.lean#L532-L534

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x2

theorem Formalism.FourierDecayAlt.P.B2x2.ae_of_compl {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) (h : μ sᶜ = 0) : ∀ᵐ x ∂μ, x ∈ s := by sorry
