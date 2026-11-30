-- Prove2me | Theorems.hex_5c.hex_e3.Thm_Formalism_FourierDecayAlt_P_S3dx4_ae_mem_UWset_and_mem_Nset
-- name    : Formalism.FourierDecayAlt.P.S3dx4.ae_mem_UWset_and_mem_Nset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:22:08.338548+00:00
-- url     : https://prove2.me/theorems/5ce3eee3-4574-5388-a4f5-48901ebbfbe5
-- title:
--   S3dx4: ae mem UWset and mem Nset
-- statement:
--   The S3dx4 construction uses the ae mem UWset and mem Nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AeSS.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AeSS.lean#L14-L24

import Definitions.hex_84.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuadAOf
import Definitions.hex_a0.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeSS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData

theorem Formalism.FourierDecayAlt.P.S3dx4.ae_mem_UWset_and_mem_Nset {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
    [SigmaFinite D.μW] [SigmaFinite D.μN] :
    ∀ᵐ p ∂(D.μW.prod D.μN), Matrix.of p.1 ∈ Formalism.QuantumDeterminants.UWset k r D.z ∧ Matrix.of p.2 ∈ Formalism.QuantumDeterminants.Nset k r := by sorry
