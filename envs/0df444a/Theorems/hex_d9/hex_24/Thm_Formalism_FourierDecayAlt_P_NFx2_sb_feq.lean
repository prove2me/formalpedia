-- Prove2me | Theorems.hex_d9.hex_24.Thm_Formalism_FourierDecayAlt_P_NFx2_sb_feq
-- name    : Formalism.FourierDecayAlt.P.NFx2.sb_feq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T15:20:33.503481+00:00
-- url     : https://prove2.me/theorems/d9243454-d3f7-4dc0-9dc2-a6abb3b21517
-- title:
--   NFx2: sb feq
-- statement:
--   The NFx2 construction uses the sb feq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConnectionRaisingConstantEq.lean#L501-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ConnectionRaisingConstantEq.lean#L501-L512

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

theorem Formalism.FourierDecayAlt.P.NFx2.sb_feq (h : SHyp P L0 QQ κ) (σ ρ : M.Ty P) (u v : ℂ) :
    (u - v) • (M.xC P σ u • lowerBlockAlt κ QQ σ ρ v -
      (M.xC P ρ u • lowerBlockAlt κ QQ σ ρ v - (M.xC P σ v * M.xC P ρ u) • (L0.ζb * (proj κ σ * proj κ ρ)))) =
      M.xC P σ u • lowerBlockAlt κ QQ σ ρ v - M.xC P σ v • lowerBlockAlt κ QQ σ ρ u := by sorry
