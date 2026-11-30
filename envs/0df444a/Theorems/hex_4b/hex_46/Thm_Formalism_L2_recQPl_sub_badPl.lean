-- Prove2me | Theorems.hex_4b.hex_46.Thm_Formalism_L2_recQPl_sub_badPl
-- name    : Formalism.L2.recQPl_sub_badPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:54:23.290637+00:00
-- url     : https://prove2.me/theorems/4b464dde-89fc-4df9-b4dd-26a0a6a159c3
-- title:
--   L2: rec QPl sub bad Pl
-- statement:
--   The L2 construction uses the rec QPl sub bad Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedLevel.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedLevel.lean#L27-L30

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

theorem Formalism.L2.recQPl_sub_badPl (D : D7) (i : D.nd.Loc) : recQPl D i ⊆ badPl D i := by sorry
