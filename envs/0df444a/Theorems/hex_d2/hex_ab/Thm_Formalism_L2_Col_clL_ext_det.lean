-- Prove2me | Theorems.hex_d2.hex_ab.Thm_Formalism_L2_Col_clL_ext_det
-- name    : Formalism.L2.Col.clL_ext_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:00:19.446411+00:00
-- url     : https://prove2.me/theorems/d2abb614-a312-59e6-a0af-7522c0ba3d5b
-- title:
--   Col: cl L ext det
-- statement:
--   The Col construction uses the cl L ext det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawExt.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawExt.lean#L58-L68

import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainLawExt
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.clL_ext_det {n : ℕ} (c : ℕ) (κ : Sp E n ≃ₗ[E] Sp E n) :
    ((LinearEquiv.det (clL_ext c κ) : Eˣ) : E) = ((LinearEquiv.det κ : Eˣ) : E) := by sorry
