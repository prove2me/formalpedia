-- Prove2me | Theorems.hex_8f.hex_e5.Thm_Formalism_L2_Ker_TE_atZero_subC
-- name    : Formalism.L2.Ker.TE.atZero_subC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:44.151317+00:00
-- url     : https://prove2.me/theorems/8fe55903-7368-5ea4-8628-cd8941e5f0ca
-- title:
--   TE: at Zero sub C
-- statement:
--   The TE construction uses the at Zero sub C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L183-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L183-L191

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.atZero_subC (G : VCx ι a b → ℂ) (hG : ContDiff ℂ ⊤ G) (L : VCx ι a b →ₗ[ℂ] VCx ι a b)
    (g : ι → Matrix (Fin a) (Fin a) ℂ) (h : ι → Matrix (Fin b) (Fin b) ℂ)
    (hL : ∀ k : DVar ι a b, L (coordX k) =
      ∑ p : Fin b × Fin a, (h k.1 p.1 k.2.1 * g k.1 k.2.2 p.2) • coordX ((k.1, p.1, p.2) : DVar ι a b))
    (P : MvPolynomial (DVar ι a b) ℂ) : atZero (fun z => G (L z)) P = atZero G (subC g h P) := by sorry
