-- Prove2me | Theorems.hex_6a.hex_8c.Thm_Formalism_L2_Col_nz_unit_notMem
-- name    : Formalism.L2.Col.nz_unit_notMem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:13.505912+00:00
-- url     : https://prove2.me/theorems/6a8c4965-3bab-521c-bf38-8da57ef664d3
-- title:
--   Col: nz unit not Mem
-- statement:
--   The Col construction uses the nz unit not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZa.lean#L85-L90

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

theorem Formalism.L2.Col.nz_unit_notMem {z : 𝓞 E} (hz : star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1) (w : HeightOneSpectrum (𝓞 E)) :
    z ∉ w.asIdeal := by sorry
