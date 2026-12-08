-- Prove2me | Theorems.hex_75.hex_88.Thm_Formalism_L2_Col_GFamS_Ev_opOn_comp
-- name    : Formalism.L2.Col.GFamS.Ev.opOn_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:58:02.257481+00:00
-- url     : https://prove2.me/theorems/7588eb0c-3a55-5f06-9fee-4ead3ca227d5
-- title:
--   Ev: op On comp
-- statement:
--   The Ev construction uses the op On comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L135-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSEv.lean#L135-L151

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_3c.hex_0e.Thm_Formalism_L2_Col_GFam_Ev_opOn_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)

theorem Formalism.L2.Col.GFamS.Ev.opOn_comp (hf : F.Free) (δ δ' : F.Pt → F.Pt)
    (hδ' : ∀ (b : F.β) (g : F.G b) (d : F.D b), ∃ g' : F.G (δ' ⟨b, d⟩).1,
      δ' ⟨b, g • d⟩ = ⟨(δ' ⟨b, d⟩).1, g' • (δ' ⟨b, d⟩).2⟩ ∧ E.tr _ g' = E.tr b g) :
    E.opOn δ ∘ₗ E.opOn δ' = E.opOn fun p => δ' (δ p) := by sorry
