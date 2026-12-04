-- Prove2me | Theorems.hex_75.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_natS_cancel
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.natS_cancel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:09:11.920487+00:00
-- url     : https://prove2.me/theorems/75925342-1de3-5ade-af11-1f1501e6e492
-- title:
--   Unramified Trace: nat S cancel
-- statement:
--   The Unramified Trace construction uses the nat S cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUAllOfSameTe.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUAllOfSameTe.lean#L16-L21

import Definitions.hex_40.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_ProjectionKernelEqFunctional
import Definitions.hex_3f.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_TNotinSq
import Definitions.hex_aa.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfSameTe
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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix
  Formalism.UG
open scoped TensorProduct Classical
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.natS_cancel (N : ℕ) (hN : (N : E) ≠ 0) (a b : Fin n → E)
    (h : ((N : ℕ) : 𝓞 E) • a = ((N : ℕ) : 𝓞 E) • b) : a = b := by sorry
