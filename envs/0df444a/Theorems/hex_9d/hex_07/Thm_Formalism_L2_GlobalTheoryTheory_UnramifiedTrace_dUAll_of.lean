-- Prove2me | Theorems.hex_9d.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUAll_of
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:10.750126+00:00
-- url     : https://prove2.me/theorems/9d07bfbc-5edd-5fa6-81da-6309f6313031
-- title:
--   Unramified Trace: d UAll of
-- statement:
--   The Unramified Trace construction uses the d UAll of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DuFormulaOfFibreCount.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DuFormulaOfFibreCount.lean#L43-L44

import Definitions.hex_92.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_EopUEq
import Definitions.hex_01.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_SumFib
import Definitions.hex_71.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DuFormulaOfFibreCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.dUAll_of (h : ∀ (D : D7) (u : D.what₂.Word) (T : Forms0 D u), DUFib0F T) : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.DUAll := by sorry
