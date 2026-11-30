-- Prove2me | Theorems.hex_a5.hex_28.Thm_Formalism_L2_Host_hasInf_even_rat
-- name    : Formalism.L2.Host.hasInf_even_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:29:11.485069+00:00
-- url     : https://prove2.me/theorems/a528c1b8-b872-44ee-82b9-8f656518f509
-- title:
--   Host: has Inf even rat
-- statement:
--   The Host construction uses the has Inf even rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L91-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean#L91-L108

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.L2.Host.hasInf_even_rat {R : Ranks} {H : Formalism.BasicNotions.Host R} {χ : HChar H.E} {m : R.Psi → ℤ}
    (h : χ.HasInf (embPsi H) (fun g => 2 * m g)) (k : H.Eˣ) (z : H.E) (hz : z * H.conj (k : H.E) = k) :
    ((χ.inf k : ℂˣ) : ℂ) = ∏ g : R.Psi, H.emb (g : R.GG) z ^ m g := by sorry
