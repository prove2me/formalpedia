-- Prove2me | Theorems.hex_9c.hex_18.Thm_Formalism_L2_paraPl_sub_badPl_of_joint
-- name    : Formalism.L2.paraPl_sub_badPl_of_joint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:08.253491+00:00
-- url     : https://prove2.me/theorems/9c1803e2-f220-5df7-9072-4e9eea5fb15b
-- title:
--   L2: para Pl sub bad Pl of joint
-- statement:
--   The L2 construction uses the para Pl sub bad Pl of joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedLevel.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedLevel.lean#L32-L35

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism Formalism.L2

theorem Formalism.L2.paraPl_sub_badPl_of_joint (D : D7) (tup : D.what₂.Tup → Fin D.R.m → Host.HChar D.host.E) (hJ : QJoint D tup)
    (i : D.nd.Loc) (j : Fin D.R.m) (hj : j.1 + 1 = D.nd.j i) : paraPl D tup i j ⊆ badPl D i := by sorry
