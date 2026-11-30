-- Prove2me | Theorems.hex_62.hex_41.Thm_Formalism_L2_Pj_span_eq_of_mul_bar
-- name    : Formalism.L2.Pj.span_eq_of_mul_bar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:47.268045+00:00
-- url     : https://prove2.me/theorems/624107bd-3369-50b0-88fa-0eb532231929
-- title:
--   Pj: span eq of mul bar
-- statement:
--   The Pj construction uses the span eq of mul bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L66-L71

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {R : Type} [CommRing R] [IsDedekindDomain R]

theorem Formalism.L2.Pj.span_eq_of_mul_bar (bar : R ≃+* R) {I₀ I₁ : Ideal R} {g₀ g₁ a : R} (hg : g₀ * g₁ ≠ 0)
    (hprod : (I₀ * I₁) * (I₀ * I₁).map (bar : R →+* R) = Ideal.span {g₀ * g₁})
    (hcop : (I₀ * I₁) ⊔ (I₀ * I₁).map (bar : R →+* R) = ⊤)
    (hg₀ : g₀ ∈ I₀) (hg₁ : g₁ ∈ I₁) (hb₀ : bar g₀ = g₀) (hb₁ : bar g₁ = g₁)
    (ha : a ∈ I₀) (hn : a * bar a = g₀) : Ideal.span {a} = I₀ := by sorry
