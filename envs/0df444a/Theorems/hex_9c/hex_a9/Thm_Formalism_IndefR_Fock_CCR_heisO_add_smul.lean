-- Prove2me | Theorems.hex_9c.hex_a9.Thm_Formalism_IndefR_Fock_CCR_heisO_add_smul
-- name    : Formalism.IndefR.Fock.CCR.heisO_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:31:18.990252+00:00
-- url     : https://prove2.me/theorems/9ca9d5e2-5f28-5116-bb23-3537922be37e
-- title:
--   CCR: heis O add smul
-- statement:
--   The CCR construction uses the heis O add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealPlaceImaginaryGeneratorReEqZero.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealPlaceImaginaryGeneratorReEqZero.lean#L40-L45

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.CCR.heisO_add_smul (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (u : WO S T) (c : ℂ) (f g : WO S T → ℂ) :
    heisO ψ S T u (f + c • g) = heisO ψ S T u f + c • heisO ψ S T u g := by sorry
