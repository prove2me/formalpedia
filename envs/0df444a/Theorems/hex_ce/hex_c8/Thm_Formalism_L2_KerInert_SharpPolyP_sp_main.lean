-- Prove2me | Theorems.hex_ce.hex_c8.Thm_Formalism_L2_KerInert_SharpPolyP_sp_main
-- name    : Formalism.L2.KerInert.SharpPolyP.sp_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:18:55.647988+00:00
-- url     : https://prove2.me/theorems/cec88f10-a46d-5f1b-ab8c-8923689d9f87
-- title:
--   Sharp Poly P: sp main
-- statement:
--   The Sharp Poly P construction uses the sp main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L484-L527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/SharpPoly.lean#L484-L527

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

theorem Formalism.L2.KerInert.SharpPolyP.sp_main (ν : ι → Fin a → ℕ) (F : (ι → Matrix (Fin a) (Fin a) ℂ) → ℂ)
    (hF : ∀ x β, (∀ τ, (x τ).det ≠ 0) → IsBor β → F (fun τ => x τ * β τ) = (∏ τ, ∏ r, β τ r r ^ ν τ r) * F x) :
    ∀ (N : ℕ) (K : ι → ℕ) (P : Pol ℂ ι a), ∑ τ, K τ = N →
      (∀ x, (∀ τ, (x τ).det ≠ 0) → eval (pt x) P = F x * ∏ τ, (x τ).det ^ K τ) →
      ∃ Q : Pol ℂ ι a, ∀ x, (∀ τ, (x τ).det ≠ 0) → F x = eval (pt x) Q := by sorry
