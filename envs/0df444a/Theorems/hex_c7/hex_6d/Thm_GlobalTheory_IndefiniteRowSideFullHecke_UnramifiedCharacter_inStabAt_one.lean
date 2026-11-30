-- Prove2me | Theorems.hex_c7.hex_6d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnramifiedCharacter_inStabAt_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.inStabAt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:29.443822+00:00
-- url     : https://prove2.me/theorems/c76dd5e7-a25c-51ef-94ce-f249424ad224
-- title:
--   Unramified Character: in Stab At one
-- statement:
--   The Unramified Character construction uses the in Stab At one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnramifiedCharacter.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UnramifiedCharacter.lean#L46-L52

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter.inStabAt_one (V : HSp D) (L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (v : HeightOneSpectrum (𝓞 D.host.F)) : InStabAt V L v 1 := by sorry
