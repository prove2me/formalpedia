-- Prove2me | Theorems.hex_bb.hex_9b.Thm_Formalism_IndefR_Fin_U1_single_ne
-- name    : Formalism.IndefR.Fin.U1.single_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:49:44.610427+00:00
-- url     : https://prove2.me/theorems/bb9b9924-3fdf-5181-8415-2bf3ed115918
-- title:
--   U1: single ne
-- statement:
--   The U1 construction uses the single ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSplitIdem.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSplitIdem.lean#L85-L87

import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_eb.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSplitIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
attribute [local instance] Classical.propDecidable
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.single_ne {v w : HeightOneSpectrum (𝓞 F)} (t : v.adicCompletion F) (h : w ≠ v) : single v t w = 0 := by sorry
