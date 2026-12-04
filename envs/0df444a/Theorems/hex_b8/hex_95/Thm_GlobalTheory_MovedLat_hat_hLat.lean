-- Prove2me | Theorems.hex_b8.hex_95.Thm_GlobalTheory_MovedLat_hat_hLat
-- name    : GlobalTheory.MovedLat.hat_hLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:37:52.333168+00:00
-- url     : https://prove2.me/theorems/b8953cc8-4060-5f63-bde3-5947e7a6a120
-- title:
--   Moved Lat: hat h Lat
-- statement:
--   The Moved Lat construction uses the hat h Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSelfDualCHLat.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSelfDualCHLat.lean#L22-L27

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.MovedLat
open GlobalTheory.AdelicLatMove GlobalTheory.AdLat Formalism.IndefR
variable {D : D7}

theorem GlobalTheory.MovedLat.hat_hLat (V : HSp D) (g : Bridge.Gf V) :
    (hat D.host.F (Bridge.hLat V g : Set (Fin V.rank → D.host.E)) : Set (Fin V.rank → RA D.host.F D.host.E)) =
      g.1.1.mulVec '' (hat D.host.F (GlobalTheory.Member.latC V : Set (Fin V.rank → D.host.E))) := by sorry
