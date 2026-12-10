-- Prove2me | Theorems.hex_d4.hex_65.Thm_Formalism_L2_Ker_lamQB_eq
-- name    : Formalism.L2.Ker.lamQB_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:42:41.130018+00:00
-- url     : https://prove2.me/theorems/d4650ea0-834a-5711-b2c6-e97bbc8da0c1
-- title:
--   Ker: lam QB eq
-- statement:
--   The Ker construction uses the lam QB eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L428-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L428-L449

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]

theorem Formalism.L2.Ker.lamQB_eq (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {kj r n c d : ℕ} (hkj : kj = r) (hn : n = r + d) {g : Sp E n ≃ₗ[E] Sp E n}
    (hg : g ∈ GLint E n P) {rr : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hrg : ∀ x, rr (Loc.inX E n c x) = Loc.inX E n c (g x)) :
    LocE.lamQB ξ kj n rr.toLinearMap = (xiZ ξ ((redMQ P g.toLinearMap).submatrix (brI hn) (brI hn)).det)⁻¹ := by sorry
