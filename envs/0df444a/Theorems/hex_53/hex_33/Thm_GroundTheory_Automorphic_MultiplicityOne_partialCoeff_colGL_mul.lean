-- Prove2me | Theorems.hex_53.hex_33.Thm_GroundTheory_Automorphic_MultiplicityOne_partialCoeff_colGL_mul
-- name    : GroundTheory.Automorphic.MultiplicityOne.partialCoeff_colGL_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:09.871666+00:00
-- url     : https://prove2.me/theorems/5333389f-cbaf-52ab-89d5-05695cc08977
-- title:
--   Multiplicity One: partial Coeff col GL mul
-- statement:
--   The Multiplicity One construction uses the partial Coeff col GL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L92-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L92-L125

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.MultiplicityOne.partialCoeff_colGL_mul {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hl : IsLeftInvariant ϕ) :
    ∀ (m k : ℕ), n - k = m → ∀ j, k ≤ j → j < n → ∀ (y : Fin j → 𝔸[K]) (g : AdelicGLn.AdelicGL K n),
      partialCoeff ϕ k (colGL j y * g) =
        (GroundTheory.Global.adelicChar K (pair (lastVec j) y) : ℂ) * partialCoeff ϕ k g := by sorry
