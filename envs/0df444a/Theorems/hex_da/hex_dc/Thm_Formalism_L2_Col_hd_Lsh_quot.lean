-- Prove2me | Theorems.hex_da.hex_dc.Thm_Formalism_L2_Col_hd_Lsh_quot
-- name    : Formalism.L2.Col.hd_Lsh_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:42:56.678957+00:00
-- url     : https://prove2.me/theorems/dadc718c-c50b-5db7-b804-fe8615ca9c22
-- title:
--   Col: hd Lsh quot
-- statement:
--   The Col construction uses the hd Lsh quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedHDisc.lean#L88-L93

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

theorem Formalism.L2.Col.hd_Lsh_quot {n : ℕ} {SG : Finset (Pl E)} (dd : DecoSet E n ST SG) (hB : BasePi ST π) (hT : π * cO E π = (T : 𝓞 E))
    (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nonempty ((dd.1.Lsh ⧸ dd.1.L.submoduleOf dd.1.Lsh) ≃ₗ[𝓞 E] (𝓞 E ⧸ Ideal.span {(T : 𝓞 E)})) := by sorry
