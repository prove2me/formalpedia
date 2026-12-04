-- Prove2me | Theorems.hex_5d.hex_3d.Thm_Formalism_L2_Col_ciOm_one
-- name    : Formalism.L2.Col.ciOm_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:20:51.724597+00:00
-- url     : https://prove2.me/theorems/5d3d2b3f-7dca-5a5b-9e7d-d707abe7ad90
-- title:
--   Col: ci Om one
-- statement:
--   The Col construction uses the ci Om one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1196-L1202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1196-L1202

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ciOm_one {a b : ℕ} (mu : E → K) (v : E → ℤ) (sq : K) (Φ : Loc.SF E K a b) (x : (Fin a → E) →ₗ[E] (Fin b → E)) :
    Loc.om mu v sq (1 : (Fin a → E) ≃ₗ[E] (Fin a → E)) (1 : (Fin b → E) ≃ₗ[E] (Fin b → E)) Φ x =
      (mu 1 * (mu 1)⁻¹ * sq ^ (-(v 1) * b) * sq ^ (v 1 * a)) * Φ x := by sorry
