-- Prove2me | Theorems.hex_81.hex_5d.Thm_Formalism_L2_KerInert_SharpPolyP_sp_dvd
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:01.92608+00:00
-- url     : https://prove2.me/theorems/815de8fc-2d1a-500e-8828-0333a2f11485
-- title:
--   Sharp Poly P: sp dvd
-- statement:
--   The Sharp Poly P construction uses the sp dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L458-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L458-L482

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

theorem Formalism.L2.KerInert.SharpPolyP.sp_dvd (w : ι → Fin a → ℕ) (P : Pol ℂ ι a)
    (hw : ∀ x β, IsBor β → eval (pt (fun τ => x τ * β τ)) P = (∏ τ, ∏ r, β τ r r ^ w τ r) * eval (pt x) P)
    (τ0 : ι) (hpos : ∀ r, 1 ≤ w τ0 r) : frDet ℂ a τ0 ∣ P := by sorry
