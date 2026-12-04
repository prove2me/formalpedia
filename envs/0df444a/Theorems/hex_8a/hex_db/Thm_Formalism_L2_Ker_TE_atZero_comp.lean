-- Prove2me | Theorems.hex_8a.hex_db.Thm_Formalism_L2_Ker_TE_atZero_comp
-- name    : Formalism.L2.Ker.TE.atZero_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:34.362292+00:00
-- url     : https://prove2.me/theorems/8adb6b4a-196d-591f-9389-b244848521da
-- title:
--   TE: at Zero comp
-- statement:
--   The TE construction uses the at Zero comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L107-L121

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.atZero_comp {κ : Type} [Fintype κ] (G : VCx ι a b → ℂ) (hG : ContDiff ℂ ⊤ G) (L : VCx ι a b →ₗ[ℂ] VCx ι a b)
    (c : DVar ι a b → κ → ℂ) (e : DVar ι a b → κ → DVar ι a b) (hL : ∀ k, L (coordX k) = ∑ p, c k p • coordX (e k p))
    (P : MvPolynomial (DVar ι a b) ℂ) :
    atZero (fun z => G (L z)) P = atZero G (aeval (fun k => ∑ p, C (c k p) * X (e k p)) P) := by sorry
