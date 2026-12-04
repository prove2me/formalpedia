-- Prove2me | Theorems.hex_9a.hex_cd.Thm_Formalism_L2_Col_mtTyG_Kg_lam
-- name    : Formalism.L2.Col.mtTyG_Kg_lam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:25:28.532289+00:00
-- url     : https://prove2.me/theorems/9acd69ef-fcbe-574d-bea7-7e8ac95647c6
-- title:
--   Col: mt Ty G Kg lam
-- statement:
--   The Col construction uses the mt Ty G Kg lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L186-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L186-L193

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

theorem Formalism.L2.Col.mtTyG_Kg_lam (j : ℕ) (M : GL (Fin R.nV) (𝓞 X.E ⧸ w.1.asIdeal)) (h1 : M ∈ (mtTyG Ch (rKg X Pr R) j w).H)
    (h2 : M ∈ (mtTyK Ch j w).H) : (mtTyG Ch (rKg X Pr R) j w).lam ⟨M, h1⟩ = (mtTyK Ch j w).lam ⟨M, h2⟩ := by sorry
