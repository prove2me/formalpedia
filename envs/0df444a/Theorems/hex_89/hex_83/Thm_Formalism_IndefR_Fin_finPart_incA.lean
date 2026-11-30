-- Prove2me | Theorems.hex_89.hex_83.Thm_Formalism_IndefR_Fin_finPart_incA
-- name    : Formalism.IndefR.Fin.finPart_incA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:05:57.199742+00:00
-- url     : https://prove2.me/theorems/8983f2a6-1914-5f70-a71c-85d9d97d6ae2
-- title:
--   Fin: fin Part inc A
-- statement:
--   The Fin construction uses the fin Part inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartPhiE.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartPhiE.lean#L24-L27

import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_0c.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartPhiE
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
variable {D : D7}

theorem Formalism.IndefR.Fin.finPart_incA (w : D.host.E) : finPart D (incA D w) = (1 : Af D.host.F) ⊗ₜ[D.host.F] w := by sorry
