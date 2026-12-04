-- Prove2me | Theorems.hex_a9.hex_40.Thm_GlobalTheory_SplitReps_exists_conjLat
-- name    : GlobalTheory.SplitReps.exists_conjLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:21:14.333901+00:00
-- url     : https://prove2.me/theorems/a94086d8-865f-5498-ab50-b78cd9875cbb
-- title:
--   Split Reps: exists conj Lat
-- statement:
--   The Split Reps construction uses the exists conj Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfFiniteIndex.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfFiniteIndex.lean#L193-L206

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AdLat GlobalTheory.UnRep.FullReps
variable {D : D7}

theorem GlobalTheory.SplitReps.exists_conjLat (V : HSp D) (hg : V.gram = 1) (hL : Bridge.hLat V 1 = stdLat D.host.E V.rank)
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (bad : ℕ) (h2 : 2 ∣ bad) (h : GA D V)
    (hs : GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) (bad * l.M) (finHom V h).1) :
    ∃ N : ℕ, (conjLat H (Bridge.hLat V (FWT.fin V h))).Unimod ∧ (conjLat H (Bridge.hLat V (FWT.fin V h))).TrivAt bad ∧
      (conjLat H (Bridge.hLat V (FWT.fin V h))).TrivAt l.M ∧ (conjLat H (Bridge.hLat V (FWT.fin V h))).LevOK N l.M ∧
      GenLat.SplitSupp H (conjLat H (Bridge.hLat V (FWT.fin V h))) := by sorry
