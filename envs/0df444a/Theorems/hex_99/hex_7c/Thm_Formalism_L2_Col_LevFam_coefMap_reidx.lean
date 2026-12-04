-- Prove2me | Theorems.hex_99.hex_7c.Thm_Formalism_L2_Col_LevFam_coefMap_reidx
-- name    : Formalism.L2.Col.LevFam.coefMap_reidx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:25.096535+00:00
-- url     : https://prove2.me/theorems/997c3780-0184-5520-aa79-e46f280532e6
-- title:
--   Lev Fam: coef Map reidx
-- statement:
--   The Lev Fam construction uses the coef Map reidx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L155-L156

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L)
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem Formalism.L2.Col.LevFam.coefMap_reidx {SG SG' : Finset (HeightOneSpectrum (𝓞 E))} (h : SG = SG') (Λ : LevFam E K n SG') :
    (Λ.reidx h).coefMap ι = (Λ.coefMap ι).reidx h := by sorry
