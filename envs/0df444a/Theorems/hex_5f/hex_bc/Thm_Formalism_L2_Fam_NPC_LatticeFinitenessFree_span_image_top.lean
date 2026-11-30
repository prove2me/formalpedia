-- Prove2me | Theorems.hex_5f.hex_bc.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_image_top
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_image_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:19.739368+00:00
-- url     : https://prove2.me/theorems/5fbc8417-13e1-519f-b63a-0e912370fc82
-- title:
--   Lattice Finiteness Free: span image top
-- statement:
--   The Lattice Finiteness Free construction uses the span image top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L88-L101

import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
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

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_image_top {L : Type*} [Field L] {K : Type*} [Field K] (e : L →+* K) {M V : Type*} [AddCommGroup M] [Module L M]
    [AddCommGroup V] [Module K V] (jm : M →ₛₗ[e] V) {ι : Type*} (b : Module.Basis ι L M)
    (hb2 : Submodule.span K (Set.range fun k => jm (b k)) = ⊤) (S : Set M) (hS : Submodule.span L S = ⊤) :
    Submodule.span K (jm '' S) = ⊤ := by sorry
