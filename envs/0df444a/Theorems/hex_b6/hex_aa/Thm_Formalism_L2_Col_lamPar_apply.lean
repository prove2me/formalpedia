-- Prove2me | Theorems.hex_b6.hex_aa.Thm_Formalism_L2_Col_lamPar_apply
-- name    : Formalism.L2.Col.lamPar_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:32.506273+00:00
-- url     : https://prove2.me/theorems/b6aa7ffe-f697-5922-9499-4b6c4b02d2eb
-- title:
--   Col: lam Par apply
-- statement:
--   The Col construction uses the lam Par apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L412-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L412-L415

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

theorem Formalism.L2.Col.lamPar_apply (h : r ≤ n) (bl : List ℕ) {H₀ : Subgroup (GL (Fin r) κ)} (lam₀ : ↥H₀ →* Kˣ) (χ : ℕ → κˣ →* Kˣ)
    (M : GL (Fin n) κ) (hM : M ∈ HPar n κ h bl H₀) :
    lamPar h bl lam₀ χ ⟨M, hM⟩ = lam₀ ⟨blk0 n κ h bl ⟨M, HPar_le h bl H₀ hM⟩, (mem_HPar.mp hM).2⟩ *
      detChar χ n r bl ⟨M, HPar_le h bl H₀ hM⟩ := by sorry
