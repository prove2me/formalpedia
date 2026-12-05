-- Prove2me | Theorems.hex_b2.hex_77.Thm_GlobalTheory_Published_HeckeFEModel_hypotheses_inhabited
-- name    : GlobalTheory.Published.HeckeFEModel.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:04:10.966989+00:00
-- url     : https://prove2.me/theorems/b27754c0-633f-5c27-84c2-142ff454a5b5
-- title:
--   Hecke FEModel: hypotheses inhabited
-- statement:
--   The Hecke FEModel construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCMTypeEmbedding.lean#L96-L108

import Mathlib
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_a4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetCharEqOneOfHasWt
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.HeckeFEModel

theorem GlobalTheory.Published.HeckeFEModel.hypotheses_inhabited (E : Type) [Field E] [NumberField E] [IsCMField E] :
    ∃ (χ : HChar E) (n : InfinitePlace E → ℤ) (a : HeightOneSpectrum (𝓞 E) →₀ ℕ),
      IsCMType (fun w : InfinitePlace E => w.embedding) ∧ IsUnitary χ ∧
      Formalism.L2.Host.HChar.HasInf χ (fun w : InfinitePlace E => w.embedding) n ∧ (∃ i, n i ≠ 0) ∧ (∀ v, ExpAt χ v (a v)) ∧
      (CompletedLBoundedInStrips → ∃ Λ Λ' : ℂ → ℂ, IsCompletedL χ n Λ ∧ IsCompletedL χ⁻¹ (fun i => -n i) Λ') := by sorry
