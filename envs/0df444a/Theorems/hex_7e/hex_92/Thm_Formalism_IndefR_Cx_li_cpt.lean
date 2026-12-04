-- Prove2me | Theorems.hex_7e.hex_92.Thm_Formalism_IndefR_Cx_li_cpt
-- name    : Formalism.IndefR.Cx.li_cpt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:41:19.179196+00:00
-- url     : https://prove2.me/theorems/7e922b66-5065-5049-8231-13375bfdddfd
-- title:
--   Cx: li cpt
-- statement:
--   The Cx construction uses the li cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L19-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L19-L48

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankISupLeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.IndefR.Cx.li_cpt (σ : K →+* ℂ) {n d : ℕ} (v : Fin d → Fin n → K) (hv : LinearIndependent K v) :
    LinearIndependent ℂ (fun i => cpt σ (v i)) := by sorry
