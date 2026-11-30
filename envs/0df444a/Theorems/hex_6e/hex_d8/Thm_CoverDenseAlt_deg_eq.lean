-- Prove2me | Theorems.hex_6e.hex_d8.Thm_CoverDenseAlt_deg_eq
-- name    : CoverDenseAlt.deg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:48.963595+00:00
-- url     : https://prove2.me/theorems/6ed8890c-9d09-5772-aab3-acfa5a782385
-- title:
--   Cover Dense Alt: deg eq
-- statement:
--   The Cover Dense Alt construction uses the deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L61-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L61-L81

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]

theorem CoverDenseAlt.deg_eq (E : HermitianBundle.{0} K) (F : Submodule (𝓞 K) E.carrier) {ι : Type} [Fintype ι]
    [DecidableEq ι] {s : ι → E.carrier} (hs : LinearIndependent (𝓞 K) s) (hm : ∀ i, s i ∈ F)
    (hc : Fintype.card ι = E.rank F) :
    idx (Submodule.span (𝓞 K) (Set.range s)) F ≠ 0 ∧
      E.degree F = Real.log (idx (Submodule.span (𝓞 K) (Set.range s)) F) -
        (1 / 2) * ∑ σ : K →+* ℂ, Real.log (gramDet E.metric σ s) := by sorry
