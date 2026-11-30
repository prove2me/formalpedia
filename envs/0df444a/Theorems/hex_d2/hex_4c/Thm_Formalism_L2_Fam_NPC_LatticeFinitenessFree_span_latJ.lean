-- Prove2me | Theorems.hex_d2.hex_4c.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_latJ
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_latJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:01.596494+00:00
-- url     : https://prove2.me/theorems/d24c9795-e1d3-5a2e-b78c-81070b8d107a
-- title:
--   Lattice Finiteness Free: span lat J
-- statement:
--   The Lattice Finiteness Free construction uses the span lat J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/HeckeStd0Of.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/HeckeStd0Of.lean#L27-L33

import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Definitions.hex_a8.hex_17.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeStd0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module Polynomial
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
variable {B}

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_latJ (j : ℕ) (w : what₂.places.Pl) : Submodule.span what₂.LL (latJ j w) = ⊤ := by sorry
