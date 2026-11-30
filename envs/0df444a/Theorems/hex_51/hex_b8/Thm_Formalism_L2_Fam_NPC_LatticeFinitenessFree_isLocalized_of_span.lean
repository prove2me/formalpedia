-- Prove2me | Theorems.hex_51.hex_b8.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_isLocalized_of_span
-- name    : Formalism.L2.Fam.NPC.LatticeFinitenessFree.isLocalized_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:36:58.83237+00:00
-- url     : https://prove2.me/theorems/51b83818-c178-4ec4-bba3-318768267b61
-- title:
--   Lattice Finiteness Free: is Localized of span
-- statement:
--   The Lattice Finiteness Free construction uses the is Localized of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L50-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/IsLocalizedOfSpan.lean#L50-L84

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
variable {O : Type*} [CommRing O] [IsDomain O] {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
  {P : Type*} [AddCommGroup P] [Module K P] [Module O P] [IsScalarTower O K P]

theorem Formalism.L2.Fam.NPC.LatticeFinitenessFree.isLocalized_of_span (N : Submodule O P) (hN : Submodule.span K (N : Set P) = ⊤) :
    IsLocalizedModule (nonZeroDivisors O) N.subtype := by sorry
