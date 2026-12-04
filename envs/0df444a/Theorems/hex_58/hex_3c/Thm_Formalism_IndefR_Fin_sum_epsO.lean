-- Prove2me | Theorems.hex_58.hex_3c.Thm_Formalism_IndefR_Fin_sum_epsO
-- name    : Formalism.IndefR.Fin.sum_epsO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:19.062313+00:00
-- url     : https://prove2.me/theorems/583cb391-f8c8-5ce5-aa47-0b1244b8c1e5
-- title:
--   Fin: sum eps O
-- statement:
--   The Fin construction uses the sum eps O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharDual.lean#L204-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharDual.lean#L204-L210

import Definitions.hex_d3.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharStd
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Topology Filter
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)

theorem Formalism.IndefR.Fin.sum_epsO (e : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ∑ a : Formalism.IndefR.PHeisTh.Ix T S, (Module.finBasis D.host.F D.host.E).repr (e a.1 a.2.1) a.2.2 • epsO S T a = e := by sorry
