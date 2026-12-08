-- Prove2me | Theorems.hex_80.hex_dd.Thm_Formalism_L2_Col_GSD_Ev_toFam_emb
-- name    : Formalism.L2.Col.GSD.Ev.toFam_emb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:38:38.432748+00:00
-- url     : https://prove2.me/theorems/80dde756-ed68-5b60-8f5c-030e474a3991
-- title:
--   Ev: to Fam emb
-- statement:
--   The Ev construction uses the to Fam emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L360-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L360-L360

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)

theorem Formalism.L2.Col.GSD.Ev.toFam_emb (φ : S.toFam.Forms) (c : S.Cl) : E.toFam.emb φ ⟨(), c⟩ = E.emb (φ ()) c := by sorry
