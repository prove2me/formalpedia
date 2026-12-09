-- Prove2me | Theorems.hex_d5.hex_3a.Thm_Formalism_L2_Col_hd_crt
-- name    : Formalism.L2.Col.hd_crt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:45:29.125182+00:00
-- url     : https://prove2.me/theorems/d53a1684-c9f1-55c8-a5d3-3f6a4dd9301a
-- title:
--   Col: hd crt
-- statement:
--   The Col construction uses the hd crt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean#L83-L86

import Definitions.hex_30.hex_59.Def_Formalism_LocalToGlobal_Columns_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_64.hex_71.Def_Formalism_LocalToGlobal_Columns_TiedHDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ST : Finset (Pl E)} {π : 𝓞 E} {T : ℕ}

theorem Formalism.L2.Col.hd_crt (hB : BasePi ST π) (hT : π * cO E π = (T : 𝓞 E)) (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nonempty ((𝓞 E ⧸ Ideal.span {(T : 𝓞 E)}) ≃ₗ[𝓞 E]
      ((∀ P : ST, 𝓞 E ⧸ P.1.asIdeal) × (∀ P : ST, 𝓞 E ⧸ (conjPrime₂ P.1).asIdeal))) := by sorry
