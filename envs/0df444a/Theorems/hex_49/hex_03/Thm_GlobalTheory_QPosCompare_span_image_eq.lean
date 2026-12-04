-- Prove2me | Theorems.hex_49.hex_03.Thm_GlobalTheory_QPosCompare_span_image_eq
-- name    : GlobalTheory.QPosCompare.span_image_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:06:19.992098+00:00
-- url     : https://prove2.me/theorems/4903af9d-c031-5e0e-ab4d-7393fc0903ea
-- title:
--   QPos Compare: span image eq
-- statement:
--   The QPos Compare construction uses the span image eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalZeroIffRationalSubspace.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalZeroIffRationalSubspace.lean#L57-L69

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.QPosCompare
variable {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : K →+* ℂ} (j : X →ₛₗ[σ] E)
variable {j}

theorem GlobalTheory.QPosCompare.span_image_eq {T : Submodule K X} {ι : Type} [Fintype ι] (b : Basis ι K T) :
    Submodule.span ℂ (j '' (T : Set X)) = Submodule.span ℂ (Set.range fun i => j (b i)) := by sorry
