-- Prove2me | Theorems.hex_bc.hex_42.Thm_Formalism_L2_KerInert_SharpPolyP_sp_eval_colSub
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_eval_colSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:03:31.271441+00:00
-- url     : https://prove2.me/theorems/bc42cb35-cbb9-5e47-870f-f27889545431
-- title:
--   Sharp Poly P: sp eval col Sub
-- statement:
--   The Sharp Poly P construction uses the sp eval col Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L329-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L329-L338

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

theorem Formalism.L2.KerInert.SharpPolyP.sp_eval_colSub (β : ι → Matrix (Fin a) (Fin a) ℂ) (x : ι → Matrix (Fin a) (Fin a) ℂ) (P : Pol ℂ ι a) :
    eval (pt x) (colSub β P) = eval (pt (fun τ => x τ * β τ)) P := by sorry
