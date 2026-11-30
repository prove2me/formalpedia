-- Prove2me | Theorems.hex_cb.hex_50.Thm_Formalism_IndefR_Eqv_isInfFam_thetaC
-- name    : Formalism.IndefR.Eqv.isInfFam_thetaC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:47:30.494684+00:00
-- url     : https://prove2.me/theorems/cb503a18-b01a-5816-9174-df58f659c07e
-- title:
--   Eqv: is Inf Fam theta C
-- statement:
--   The Eqv construction uses the is Inf Fam theta C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/InfFam.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/InfFam.lean#L91-L97

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_a8.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfEmbUnique
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField NumberField.InfinitePlace.Completion
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.IndefR.Eqv.isInfFam_thetaC : IsInfFam (D := D) (thetaC D) := by sorry
