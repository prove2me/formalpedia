-- Prove2me | Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_rowTyG_Kg_lam
-- name    : Formalism.L2.Col.rowTyG_Kg_lam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:25:36.496598+00:00
-- url     : https://prove2.me/theorems/a5c238cc-4cff-579a-b472-f72363dda659
-- title:
--   Col: row Ty G Kg lam
-- statement:
--   The Col construction uses the row Ty G Kg lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L169-L171

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (w : {w // w ∈ Pr.vGs})

theorem Formalism.L2.Col.rowTyG_Kg_lam (M : GL (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) (h1 : M ∈ (rowTyG Ch (rKg X Pr R) w).H)
    (h2 : M ∈ (rowTyK Ch w).H) : (rowTyG Ch (rKg X Pr R) w).lam ⟨M, h1⟩ = (rowTyK Ch w).lam ⟨M, h2⟩ := by sorry
