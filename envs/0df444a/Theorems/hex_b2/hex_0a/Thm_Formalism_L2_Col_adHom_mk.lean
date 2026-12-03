-- Prove2me | Theorems.hex_b2.hex_0a.Thm_Formalism_L2_Col_adHom_mk
-- name    : Formalism.L2.Col.adHom_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:36:20.320067+00:00
-- url     : https://prove2.me/theorems/b20a7246-f3b5-5f84-bce8-c17a498f9c40
-- title:
--   Col: ad Hom mk
-- statement:
--   The Col construction uses the ad Hom mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean#L203-L205

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
variable [NeZero n] (ST SG : Finset (Pl E))
variable (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.adHom_mk (γ : URat hc n) (k : JH hc n ST SG H) :
    adHom hc n ST SG H ((γ, (k : JH hc n ST SG H ⧸ (redH hc n ST SG H).ker)) : AdG hc n ST SG H) =
      (ratHom hc n γ, redH hc n ST SG H k) := by sorry
