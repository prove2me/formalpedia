-- Prove2me | Theorems.hex_98.hex_d0.Thm_P2M_Formalism_IndefR_flipTwoThree_actHom_mul__79e6f2ff1b00
-- name    : P2M_Formalism_IndefR_flipTwoThree_actHom_mul__79e6f2ff1b00
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:56:08.616133+00:00
-- url     : https://prove2.me/theorems/98d0d9c4-0a9e-54ad-a08a-946ba4a4ff37
-- title:
--   P2 M Formalism Indef R flip Two Three act Hom mul  79e6f2ff1b00: P2 M Formalism Indef R flip Two Three act Hom mul  79e6f2ff1b00
-- statement:
--   The P2 M Formalism Indef R flip Two Three act Hom mul  79e6f2ff1b00 construction uses the P2 M Formalism Indef R flip Two Three act Hom mul  79e6f2ff1b00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L35-L40

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem P2M_Formalism_IndefR_flipTwoThree_actHom_mul__79e6f2ff1b00 (V W : HSp D) (g g' : GA D V) (h h' : GA D W) (w : WA V W) :
    actHom V W g h (actHom V W g' h' w) = actHom V W (g * g') (h * h') w := by sorry

alias «Formalism».«IndefR».«flipTwoThree».«actHom_mul'» := P2M_Formalism_IndefR_flipTwoThree_actHom_mul__79e6f2ff1b00
