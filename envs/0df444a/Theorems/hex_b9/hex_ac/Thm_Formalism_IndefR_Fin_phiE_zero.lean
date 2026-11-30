-- Prove2me | Theorems.hex_b9.hex_ac.Thm_Formalism_IndefR_Fin_phiE_zero
-- name    : Formalism.IndefR.Fin.phiE_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:04:39.17171+00:00
-- url     : https://prove2.me/theorems/b9ac3a8d-5354-47ae-a0b0-b4cc219348d6
-- title:
--   Fin: phi E zero
-- statement:
--   The Fin construction uses the phi E zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L177-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L177-L178

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (v : HeightOneSpectrum (𝓞 D.host.F))

theorem Formalism.IndefR.Fin.phiE_zero : phiE v (0 : v.adicCompletion D.host.F) = 0 := by sorry
