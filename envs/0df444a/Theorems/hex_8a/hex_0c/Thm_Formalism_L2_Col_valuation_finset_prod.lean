-- Prove2me | Theorems.hex_8a.hex_0c.Thm_Formalism_L2_Col_valuation_finset_prod
-- name    : Formalism.L2.Col.valuation_finset_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:56:32.588992+00:00
-- url     : https://prove2.me/theorems/8a0cc69f-135a-5a69-b884-26cc2a6a007e
-- title:
--   Col: valuation finset prod
-- statement:
--   The Col construction uses the valuation finset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwistedLocalisationComparable.lean#L237-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwistedLocalisationComparable.lean#L237-L248

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι]

theorem Formalism.L2.Col.valuation_finset_prod (w : HeightOneSpectrum (𝓞 K)) (f : ι → K) (hf : ∀ τ, f τ ≠ 0) (s : Finset ι) :
    vAdd w (∏ τ ∈ s, f τ) = ∑ τ ∈ s, vAdd w (f τ) := by sorry
