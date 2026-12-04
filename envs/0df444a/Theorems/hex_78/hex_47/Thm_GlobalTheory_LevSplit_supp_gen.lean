-- Prove2me | Theorems.hex_78.hex_47.Thm_GlobalTheory_LevSplit_supp_gen
-- name    : GlobalTheory.LevSplit.supp_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:06:58.852569+00:00
-- url     : https://prove2.me/theorems/7847b67a-9849-5211-bab6-110f12d61a1b
-- title:
--   Lev Split: supp gen
-- statement:
--   The Lev Split construction uses the supp gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelHyperspecialTrivialCharacterSplitsOffPlaces.lean#L417-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LevelHyperspecialTrivialCharacterSplitsOffPlaces.lean#L417-L424

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevSplit
open Formalism.IndefR.Lev Formalism.L2.DIV
variable {D : D7}

theorem GlobalTheory.LevSplit.supp_gen {R T : Type} [CommRing R] [CommRing T] {n : ℕ} (ψ : R →+* T) (f : R) (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, f * (M - 1) i j = (M - 1) i j) : ψ f • (M.map ψ - 1) = M.map ψ - 1 := by sorry
