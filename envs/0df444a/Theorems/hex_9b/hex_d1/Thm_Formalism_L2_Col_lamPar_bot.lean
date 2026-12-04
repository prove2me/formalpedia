-- Prove2me | Theorems.hex_9b.hex_d1.Thm_Formalism_L2_Col_lamPar_bot
-- name    : Formalism.L2.Col.lamPar_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:35.237158+00:00
-- url     : https://prove2.me/theorems/9bd1088f-4111-5e4d-8b4b-a5cf3ac20d32
-- title:
--   Col: lam Par bot
-- statement:
--   The Col construction uses the lam Par bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L94-L99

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
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}

theorem Formalism.L2.Col.lamPar_bot (h : r ≤ n) (bl : List ℕ) (χ : ℕ → κˣ →* Kˣ) (M : GL (Fin n) κ)
    (h1 : M ∈ HPar n κ h bl ⊥) (h2 : M ∈ HK n κ r bl) :
    lamPar h bl (1 : ↥(⊥ : Subgroup (GL (Fin r) κ)) →* Kˣ) χ ⟨M, h1⟩ = lamK χ n r bl ⟨M, h2⟩ := by sorry
