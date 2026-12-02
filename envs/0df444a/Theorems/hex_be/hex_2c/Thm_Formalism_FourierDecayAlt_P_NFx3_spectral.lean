-- Prove2me | Theorems.hex_be.hex_2c.Thm_Formalism_FourierDecayAlt_P_NFx3_spectral
-- name    : Formalism.FourierDecayAlt.P.NFx3.spectral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:16.270526+00:00
-- url     : https://prove2.me/theorems/be2c7a4d-981b-5ad4-b738-c7c703454938
-- title:
--   NFx3: spectral
-- statement:
--   The NFx3 construction uses the spectral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L360-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L360-L422

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
  {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.NFx3.spectral (hT22 : RadialDecompositionSpectral) (hTy : M.TyComplete) (hpl : IsPlace P z z' π π')
    (Xo : ActualOps P.k P.r z z' π π')
    (hop : ∀ Y l i, Commute (Xo.t Y 1 1) (Xo.op l i)) (hfn : ∀ Y j, Commute (Xo.t Y 1 1) (Xo.fn j)) :
    ∃ Pj : M.Ty P → Module.End ℂ (RadSp P.k P.r z z' π π'),
      (∑ ρ, Pj ρ = 1) ∧ (∀ ρ σ, Pj ρ * Pj σ = if ρ = σ then Pj ρ else 0) ∧
      (∀ Y, Xo.t Y 1 1 = Xo.fn 4 * ∑ ρ, M.xC P ρ Y • Pj ρ) ∧
      (∀ ρ l i, Commute (Pj ρ) (Xo.op l i)) ∧ (∀ ρ j, Commute (Pj ρ) (Xo.fn j)) := by sorry
