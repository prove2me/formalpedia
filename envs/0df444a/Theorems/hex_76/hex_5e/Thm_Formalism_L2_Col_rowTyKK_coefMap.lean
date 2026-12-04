-- Prove2me | Theorems.hex_76.hex_5e.Thm_Formalism_L2_Col_rowTyKK_coefMap
-- name    : Formalism.L2.Col.rowTyKK_coefMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:25.920019+00:00
-- url     : https://prove2.me/theorems/765e2cc4-6ecc-5d87-8214-8bbe4bcf87b6
-- title:
--   Col: row Ty KK coef Map
-- statement:
--   The Col construction uses the row Ty KK coef Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L326-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L326-L335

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
variable (X : Fields) (L : Type) [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
variable {X L ι}
variable {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
variable (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
set_option maxHeartbeats 800000

theorem Formalism.L2.Col.rowTyKK_coefMap (μ : Tup X.F X.E X.K S) :
    rowTyKK (Ch.coefMap (L := L) (ι := ι)) sel (tupMap ι S μ) =
      ((rowTyKK Ch sel μ).coefMap ι).reidx (rowSG_coefMap sel μ) := by sorry
