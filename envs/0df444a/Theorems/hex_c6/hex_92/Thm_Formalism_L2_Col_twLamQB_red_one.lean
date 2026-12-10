-- Prove2me | Theorems.hex_c6.hex_92.Thm_Formalism_L2_Col_twLamQB_red_one
-- name    : Formalism.L2.Col.twLamQB_red_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T10:49:41.150924+00:00
-- url     : https://prove2.me/theorems/c69282ad-8412-58c9-9ea8-6d0732fc2c9e
-- title:
--   Col: tw Lam QB red one
-- statement:
--   The Col construction uses the tw Lam QB red one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DiagUnitMemAndNormalizesKOne.lean#L22-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DiagUnitMemAndNormalizesKOne.lean#L22-L56

import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Col.twLamQB_red_one (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {kj n' N : ℕ} (hn : n' ≤ N) (y : Sp E N ≃ₗ[E] Sp E N)
    (hent : ∀ s t : Fin N, kj ≤ s.1 → s.1 < n' → kj ≤ t.1 → t.1 < n' →
      IntAt P (y (Pi.single t 1) s) ∧ redP P (y (Pi.single t 1) s) = if s = t then 1 else 0) :
    LocE.lamQB ξ kj n' (y : Sp E N →ₗ[E] Sp E N) = 1 := by sorry
