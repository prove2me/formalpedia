-- Prove2me | Theorems.hex_53.hex_da.Thm_Formalism_L2_DIV_ps_nfL_symm
-- name    : Formalism.L2.DIV.ps_nfL_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:29:43.656392+00:00
-- url     : https://prove2.me/theorems/53da2803-f16e-4b67-98ae-d6f4412ee0e4
-- title:
--   DIV: ps nf L symm
-- statement:
--   The DIV construction uses the ps nf L symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean#L78-L84

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem Formalism.L2.DIV.ps_nfL_symm {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (F F' : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    star (Formalism.L2.Col.nfL lam F F') = Formalism.L2.Col.nfL lam F' F := by sorry
