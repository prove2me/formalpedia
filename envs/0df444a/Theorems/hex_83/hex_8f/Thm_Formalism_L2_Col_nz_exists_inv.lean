-- Prove2me | Theorems.hex_83.hex_8f.Thm_Formalism_L2_Col_nz_exists_inv
-- name    : Formalism.L2.Col.nz_exists_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:50:23.24952+00:00
-- url     : https://prove2.me/theorems/838fb19d-3c1b-5d66-a9bb-b72efba4eda2
-- title:
--   Col: nz exists inv
-- statement:
--   The Col construction uses the nz exists inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L75-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L75-L83

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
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
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.nz_exists_inv {z : 𝓞 E} (hz : star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1) :
    ∃ z' : 𝓞 E, z' * z = 1 ∧ ((z' : 𝓞 E) : E) = star ((z : 𝓞 E) : E) := by sorry
