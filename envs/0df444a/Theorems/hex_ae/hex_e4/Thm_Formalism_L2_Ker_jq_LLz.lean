-- Prove2me | Theorems.hex_ae.hex_e4.Thm_Formalism_L2_Ker_jq_LLz
-- name    : Formalism.L2.Ker.jq_LLz
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:41:47.26521+00:00
-- url     : https://prove2.me/theorems/aee40f78-e60c-581f-a32c-7cfc493d028f
-- title:
--   Ker: jq LLz
-- statement:
--   The Ker construction uses the jq LLz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L396-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L396-L426

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]

theorem Formalism.L2.Ker.jq_LLz {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {kj n c : ℕ} {g : Sp E n ≃ₗ[E] Sp E n}
    {rr : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hr : rr ∈ LocE.JQ P q kj n c)
    (hrg : ∀ x, rr (Loc.inX E n c x) = Loc.inX E n c (g x)) : LLz kj (redMQ P g.toLinearMap) := by sorry
