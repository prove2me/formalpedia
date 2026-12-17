-- Prove2me | Theorems.hex_b8.hex_9d.Thm_GlobalTheory_T_sphere_mean_normalized_groups
-- name    : GlobalTheory.T.sphere_mean_normalized_groups
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:34:42.079245+00:00
-- url     : https://prove2.me/theorems/b89d96df-08c0-54f8-9665-971d79370d9d
-- title:
--   T: sphere mean normalized groups
-- statement:
--   The T construction uses the sphere mean normalized groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanNormalizedGroupsStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanNormalizedGroupsStatement.lean#L9-L14

import Mathlib
import Definitions.hex_b5.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroups
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_68.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroupsStatement
import Theorems.hex_e7.hex_ae.Thm_GlobalTheory_CompanionTheory_Relay_sphere_mean_normalized_groups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sphere_mean_normalized_groups : ∀ (n e : ℕ) (h : HermNorm n) (G : (Fin e × Fin n → ℂ) → ℝ),
  IntegrableOn (fun u => G (nrmGroups h e u)) (ballProd h e) →
    Integrable (fun π : Fin (e + 1) → Fin n → ℂ => G (nrmGroups h e (coefRows h π))) (gaussM (e + 1) n) ∧
      ∫ π, G (nrmGroups h e (coefRows h π)) ∂(gaussM (e + 1) n) =
        (gaussM (e + 1) n Set.univ).toReal * sphereMean h e G := by sorry
