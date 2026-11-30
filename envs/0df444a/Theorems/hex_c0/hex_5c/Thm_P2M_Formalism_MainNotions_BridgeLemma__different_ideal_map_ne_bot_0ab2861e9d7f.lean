-- Prove2me | Theorems.hex_c0.hex_5c.Thm_P2M_Formalism_MainNotions_BridgeLemma__different_ideal_map_ne_bot_0ab2861e9d7f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__different_ideal_map_ne_bot_0ab2861e9d7f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:59:56.957001+00:00
-- url     : https://prove2.me/theorems/c05c9d8b-f798-5f9c-b007-c75690524c9e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  different ideal map ne bot 0ab2861e9d7f: P2 M Formalism Main Notions Bridge Lemma  different ideal map ne bot 0ab2861e9d7f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  different ideal map ne bot 0ab2861e9d7f construction uses the P2 M Formalism Main Notions Bridge Lemma  different ideal map ne bot 0ab2861e9d7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DifferentIdealMapNeBot.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/DifferentIdealMapNeBot.lean#L28-L31

import Definitions.hex_36.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericDetOfFlagProductBound
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__different_ideal_map_ne_bot_0ab2861e9d7f : (Ideal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) (differentIdeal ℤ (𝓞 D.host.F)) :
    Ideal (𝓞 D.host.E)) ≠ ⊥ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«different_ideal_map_ne_bot» := P2M_Formalism_MainNotions_BridgeLemma__different_ideal_map_ne_bot_0ab2861e9d7f
