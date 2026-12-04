-- Prove2me | Theorems.hex_cd.hex_c3.Thm_Formalism_L2_Col_Br_coefLast_monomial
-- name    : Formalism.L2.Col.Br.coefLast_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:03:39.028857+00:00
-- url     : https://prove2.me/theorems/cdc35de1-e536-533c-bbbc-4c96ea8dc4a2
-- title:
--   Br: coef Last monomial
-- statement:
--   The Br construction uses the coef Last monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteSumNonzeroLargeDepth.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteSumNonzeroLargeDepth.lean#L97-L102

import Mathlib
import Definitions.hex_a0.hex_5e.Def_Formalism_LocalToGlobal_Columns_ColForms
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.Br
variable {K : Type} [Field K] {ι : Type} {N n : ℕ} (hN : N = n + 1)
open Classical

theorem Formalism.L2.Col.Br.coefLast_monomial (b : ι → Fin n → ℕ) (m : ι × Fin N × Fin N →₀ ℕ) :
    coefLast (K := K) hN b (monomial m 1) =
      if IsTop hN b m then monomial (m.comapDomain (upVar hN) (upVar_inj hN).injOn) (1 : K) else 0 := by sorry
