-- Prove2me | Theorems.hex_a3.hex_dc.Thm_Formalism_L2_Col_GFam_Ev_opOn_apply
-- name    : Formalism.L2.Col.GFam.Ev.opOn_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:56:57.499984+00:00
-- url     : https://prove2.me/theorems/a3dc0cad-354c-5c28-acf6-5a6ae8eb4ecf
-- title:
--   Ev: op On apply
-- statement:
--   The Ev construction uses the op On apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L114-L115

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_0a.hex_fc.Thm_Formalism_L2_Col_GSD_Ev_opOn_apply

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
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)

theorem Formalism.L2.Col.GFam.Ev.opOn_apply (δ : F.Pt → F.Pt) (Φ : F.Cl → E.Y → ℂ) (c : F.Cl) :
    E.opOn δ Φ c = E.trPt (δ (F.repPt c)) (Φ (F.cls (δ (F.repPt c)))) := by sorry
