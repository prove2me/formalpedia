-- Prove2me | Theorems.hex_7b.hex_8b.Thm_Formalism_FourierDecayAlt_P_NFx2_sb_roots
-- name    : Formalism.FourierDecayAlt.P.NFx2.sb_roots
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T16:38:48.656799+00:00
-- url     : https://prove2.me/theorems/7b8b86aa-3c31-492d-8ea4-70d84a26bff6
-- title:
--   NFx2: sb roots
-- statement:
--   The NFx2 construction uses the sb roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConnectionRaisingConstantEq.lean#L549-L592
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConnectionRaisingConstantEq.lean#L549-L592

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_81.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsPFSum
import Definitions.hex_4e.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConnectionRaisingConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {L0 : PreLevel A P.r}
  {QQ : ℂ → Matrix (Fin 2) (Fin 2) A} {κ : (M.Ty P → ℂ) →ₐ[ℂ] A}

theorem Formalism.FourierDecayAlt.P.NFx2.sb_roots (hP : P.OK) {σ ρ : M.Ty P} (hne : σ ≠ ρ) {c : ℂ}
    (hc : ∀ u, M.xC P σ u * (u + c - 1) = M.xC P ρ u * (u + c)) :
    ∃ m ∈ Icc 1 (P.k - 1), M.Up P m ρ σ ∧ c = ((M.rho P ρ m : ℝ) : ℂ) + 1 := by sorry
