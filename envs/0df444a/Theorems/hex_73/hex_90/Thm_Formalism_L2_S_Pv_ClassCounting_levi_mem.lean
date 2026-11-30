-- Prove2me | Theorems.hex_73.hex_90.Thm_Formalism_L2_S_Pv_ClassCounting_levi_mem
-- name    : Formalism.L2.S.Pv.ClassCounting.levi_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:35:32.586606+00:00
-- url     : https://prove2.me/theorems/7390f88a-e250-4adb-858a-8e5644effaea
-- title:
--   Class Counting: levi mem
-- statement:
--   The Class Counting construction uses the levi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/DdSPowLeOne.lean#L24-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/DdSPowLeOne.lean#L24-L80

import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_41.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdSPowLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW PI.TermsAtPtFiniteW.FrameW Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.S.Pv.ClassCounting.levi_mem (Λ : Submodule (𝓞 E) S.V) (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (e f : Fin r → S.V) (L : Submodule (𝓞 E) S.V)
    (hΛ : Λ = latSpan aa e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f)
    (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
    (hL : ∀ x ∈ L, ∀ a, S.hT (e a) x = 0 ∧ S.hT (f a) x = 0)
    (haa : ∀ a c : Fin r, c ≤ a → aa a ≤ aa c) (haa0 : ∀ a, aa a ≠ 0)
    (U U' : Matrix (Fin r) (Fin r) E)
    (hU : ∀ c a, (a < c → U c a = 0) ∧ ∃ o : 𝓞 E, (o : E) = U c a)
    (hU' : ∀ c a, (c < a → U' c a = 0) ∧ ∃ o : 𝓞 E, (o : E) = U' c a)
    {v : S.V} (hv : v ∈ Λ) : psiF e f U U' v ∈ Λ := by sorry
