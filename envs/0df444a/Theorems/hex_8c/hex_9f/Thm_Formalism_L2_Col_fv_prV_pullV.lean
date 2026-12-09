-- Prove2me | Theorems.hex_8c.hex_9f.Thm_Formalism_L2_Col_fv_prV_pullV
-- name    : Formalism.L2.Col.fv_prV_pullV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:17:32.672456+00:00
-- url     : https://prove2.me/theorems/8c9f4beb-cacd-53ad-8a94-63a01832e456
-- title:
--   Col: fv pr V pull V
-- statement:
--   The Col construction uses the fv pr V pull V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedFv.lean#L28-L38

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.Col.fv_prV_pullV (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (z : Fin n → E) (i : Fin n) :
    prV (E := E) v (pullV y z i) =
      (((bc (prV (E := E) v) y)⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)).1 *ᵥ
        fun a => inclE (F := F) (v.adicCompletion F) (z a)) i := by sorry
