-- Prove2me | Theorems.hex_52.hex_6e.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_foldT_transl
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.foldT_transl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:54:56.873264+00:00
-- url     : https://prove2.me/theorems/526e9424-08d0-51f8-ae1d-9ce941940cf5
-- title:
--   Partial Bessel Properness: fold T transl
-- statement:
--   The Partial Bessel Properness construction uses the fold T transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L432-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L432-L439

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.foldT_transl {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : B.Mat k n) :
    ∀ (ts : List (ℂ × Fin (2 * n + k + 1) × Fin (2 * n + k + 1))) (Ψ : B.Mat k n → E),
      foldT ts (fun g => Ψ (s * g)) = fun g => foldT ts Ψ (s * g)
  := by sorry
