-- Prove2me | Theorems.hex_6a.hex_f9.Thm_Formalism_IndefR_FWT_extB_indep
-- name    : Formalism.IndefR.FWT.extB_indep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:32:28.010155+00:00
-- url     : https://prove2.me/theorems/6af93b93-88c7-5d4c-aa89-9fad0b2860d8
-- title:
--   FWT: ext B indep
-- statement:
--   The FWT construction uses the ext B indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FWExist.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FWExist.lean#L52-L56

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]

theorem Formalism.IndefR.FWT.extB_indep (σ : L →+* ℂ) {w : Fin n → H} (hw : LinearIndependent ℂ w) {m : ℕ} {x : Fin m → Fin n → L}
    (hx : LinearIndependent L x) : LinearIndependent ℂ fun k => extB σ w (x k) := by sorry
