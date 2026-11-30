-- Prove2me | Theorems.hex_a6.hex_32.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_top_of_image
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_top_of_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:19.701946+00:00
-- url     : https://prove2.me/theorems/a63292c1-fb28-519f-8e0e-9d39cf924476
-- title:
--   Lattice Finiteness Free: span top of image
-- statement:
--   The Lattice Finiteness Free construction uses the span top of image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L11-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L11-L43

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

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_top_of_image {L : Type*} [Field L] (e : L →+* ℂ) {M V : Type*} [AddCommGroup M] [Module L M] [AddCommGroup V]
    [Module ℂ V] (jm : M →ₛₗ[e] V) {ι : Type*} (b : Module.Basis ι L M) (hb1 : LinearIndependent ℂ (fun k => jm (b k)))
    (hb2 : Submodule.span ℂ (Set.range fun k => jm (b k)) = ⊤) (S : Set M) (hS : Submodule.span ℂ (jm '' S) = ⊤) :
    Submodule.span L S = ⊤ := by sorry
