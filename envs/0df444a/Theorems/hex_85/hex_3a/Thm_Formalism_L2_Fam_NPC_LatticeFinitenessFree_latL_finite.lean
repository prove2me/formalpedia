-- Prove2me | Theorems.hex_85.hex_3a.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_latL_finite
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.latL_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:34.347778+00:00
-- url     : https://prove2.me/theorems/853ae9c5-c2f0-5339-b3af-7fa11a0c63e8
-- title:
--   Lattice Finiteness Free: lat L finite
-- statement:
--   The Lattice Finiteness Free construction uses the lat L finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/JMtInjective.lean#L36-L39

import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.latL_finite (i : LocT B) : (latL B i).Finite := by sorry
