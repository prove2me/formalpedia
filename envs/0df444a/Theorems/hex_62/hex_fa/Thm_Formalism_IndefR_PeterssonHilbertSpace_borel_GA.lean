-- Prove2me | Theorems.hex_62.hex_fa.Thm_Formalism_IndefR_PeterssonHilbertSpace_borel_GA
-- name    : Formalism.IndefR.PeterssonHilbertSpace.borel_GA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:07:35.470852+00:00
-- url     : https://prove2.me/theorems/62faba54-cb72-52dd-9ffa-fb96ab6206d2
-- title:
--   Petersson Hilbert Space: borel GA
-- statement:
--   The Petersson Hilbert Space construction uses the borel GA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/MeasurableMulGA.lean#L21-L22

import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_7c.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_MeasurableMulGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.PeterssonHilbertSpace.borel_GA (V : HSp D) : BorelSpace (GA D V) := by sorry
