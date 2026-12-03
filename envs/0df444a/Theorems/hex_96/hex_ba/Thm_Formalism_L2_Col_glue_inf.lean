-- Prove2me | Theorems.hex_96.hex_ba.Thm_Formalism_L2_Col_glue_inf
-- name    : Formalism.L2.Col.glue_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:53.943451+00:00
-- url     : https://prove2.me/theorems/96ba4a9d-ddde-599c-877f-719a45046e18
-- title:
--   Col: glue inf
-- statement:
--   The Col construction uses the glue inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1019-L1040
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1019-L1040

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.glue_inf {I J : Ideal (𝓞 E)} (hJI : ∀ p ∈ J, cO E p ∈ I) (hcop : ∃ e ∈ I, ∃ e' ∈ J, e + e' = 1)
    {N B : Submodule (𝓞 E) (Sp E n)} (hN : IsUnimodular (hStd E n) N) (hBN : B ≤ N) (hIN : I • N ≤ B) :
    (B ⊔ I • dual (hStd E n) B) ⊓ N = B := by sorry
