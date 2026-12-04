-- Prove2me | Theorems.hex_86.hex_b9.Thm_Formalism_L2_Col_mem_twId
-- name    : Formalism.L2.Col.mem_twId
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:03:04.712283+00:00
-- url     : https://prove2.me/theorems/86b982a0-9af4-5da4-99d9-2c4ef30cce20
-- title:
--   Col: mem tw Id
-- statement:
--   The Col construction uses the mem tw Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L220-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StandardDeltaIntegralCoeffs.lean#L220-L223

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mem_twId (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (a : K) :
    a ∈ twId lam M ↔ ∀ (w : HeightOneSpectrum (𝓞 K)) (B : ι → GL (Fin n) K), (∀ τ, IsBasisAt w (M τ) (B τ)) →
      detTwK lam B⁻¹ * a ∈ localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by sorry
