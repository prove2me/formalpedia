-- Prove2me | Theorems.hex_ca.hex_39.Thm_Formalism_IndefR_Cx_CxData_indep_of_orth
-- name    : Formalism.IndefR.Cx.CxData.indep_of_orth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:25:28.152554+00:00
-- url     : https://prove2.me/theorems/ca39caf0-fc31-597f-843c-21fa12d33c6f
-- title:
--   Cx Data: indep of orth
-- statement:
--   The Cx Data construction uses the indep of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinrankISupLeSum.lean#L109-L114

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
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)

theorem Formalism.IndefR.Cx.CxData.indep_of_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : Bs.Ix → Submodule ℂ E)
    (h : ∀ p q, p ≠ q → ∀ e ∈ T p, ∀ e' ∈ T q, ⟪e, e'⟫_ℂ = 0) : iSupIndep T := by sorry
