-- Prove2me | Theorems.hex_88.hex_f3.Thm_GlobalTheory_AdelicLatMove_actO_rankOne
-- name    : GlobalTheory.AdelicLatMove.actO_rankOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:07.147668+00:00
-- url     : https://prove2.me/theorems/88f313ea-92d3-5e94-b24c-243035262d7d
-- title:
--   Adelic Lat Move: act O rank One
-- statement:
--   The Adelic Lat Move construction uses the act O rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L175-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemLatOIffExistsActO.lean#L175-L203

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}

theorem GlobalTheory.AdelicLatMove.actO_rankOne (S T : HSp D) (g : GA D S) (h : GA D T) (a : D.host.E) (s : Fin S.rank → EAf D)
    (t : Fin T.rank → EAf D) :
    actO S T g h (rankOne S T a s t) =
      rankOne S T a ((mt S g).map (toEAf D) *ᵥ s) ((mt T h).map (toEAf D) *ᵥ t) := by sorry
