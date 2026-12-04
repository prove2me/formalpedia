-- Prove2me | Theorems.hex_b7.hex_82.Thm_Formalism_IndefR_Fin_betaO_eq_zero_of
-- name    : Formalism.IndefR.Fin.betaO_eq_zero_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:14.572434+00:00
-- url     : https://prove2.me/theorems/b782acf5-8f07-5032-9ffd-24ebede65ce1
-- title:
--   Fin: beta O eq zero of
-- statement:
--   The Fin construction uses the beta O eq zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharDual.lean#L217-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/CharDual.lean#L217-L234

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

theorem Formalism.IndefR.Fin.betaO_eq_zero_of (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (h : LamO S T γ = 0)
    (e : Matrix (Fin T.rank) (Fin S.rank) D.host.E) : betaO S T e γ = 0 := by sorry
