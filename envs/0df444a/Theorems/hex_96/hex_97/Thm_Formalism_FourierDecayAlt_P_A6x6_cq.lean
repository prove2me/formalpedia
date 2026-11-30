-- Prove2me | Theorems.hex_96.hex_97.Thm_Formalism_FourierDecayAlt_P_A6x6_cq
-- name    : Formalism.FourierDecayAlt.P.A6x6.cq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:51:50.58866+00:00
-- url     : https://prove2.me/theorems/969779a2-bf2b-46c3-a77e-31d394c670a2
-- title:
--   A6x6: cq
-- statement:
--   The A6x6 construction uses the cq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaussSumModulusOfLattice.lean#L291-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaussSumModulusOfLattice.lean#L291-L295

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_f7.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralLatticeRefinementIdentity
import Definitions.hex_25.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussSumModulusOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.A6x6
open Formalism.FourierDecayAlt.P.A5x5
variable {K : Type} [CommRing K] {m : ℕ} (ψ : AddChar K ℂ)
variable {M : Matrix (Fin m) (Fin m) K}
variable {L Λ : AddSubgroup K}
variable {ψ}

theorem Formalism.FourierDecayAlt.P.A6x6.cq (hInv : LatInvN Λ (gaussF ψ L M)) {x x' : Fin m → K} (hx : x' ∈ PL L m)
    (hl : x - x' ∈ PL Λ m) :
    ψ (Ring.inverse 2 * (x ⬝ᵥ M *ᵥ x)) = ψ (Ring.inverse 2 * (x' ⬝ᵥ M *ᵥ x')) := by sorry
