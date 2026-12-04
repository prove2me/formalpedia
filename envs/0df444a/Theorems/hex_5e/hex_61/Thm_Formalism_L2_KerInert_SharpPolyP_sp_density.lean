-- Prove2me | Theorems.hex_5e.hex_61.Thm_Formalism_L2_KerInert_SharpPolyP_sp_density
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_density
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:26:54.493864+00:00
-- url     : https://prove2.me/theorems/5e611416-d662-58fa-aa35-a80f1f7669a7
-- title:
--   Sharp Poly P: sp density
-- statement:
--   The Sharp Poly P construction uses the sp density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L308-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L308-L327

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem Formalism.L2.KerInert.SharpPolyP.sp_density {R : Pol ℂ ι a}
    (h : ∀ x : ι → Matrix (Fin a) (Fin a) ℂ, (∀ τ, (x τ).det ≠ 0) → eval (pt x) R = 0) : R = 0 := by sorry
