-- Prove2me | Theorems.hex_81.hex_12.Thm_GlobalTheory_FinPl_PsiUnit_entry_line
-- name    : GlobalTheory.FinPl.PsiUnit.entry_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:42:20.756595+00:00
-- url     : https://prove2.me/theorems/81128ec8-afba-52f2-a469-436563605049
-- title:
--   Psi Unit: entry line
-- statement:
--   The Psi Unit construction uses the entry line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiUnipotentTrivialOnLevel.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PsiUnipotentTrivialOnLevel.lean#L75-L84

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiUnipotentTrivialOnLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.FinPl GlobalTheory.FinPlLoc Filter Topology
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PsiUnit
variable {D : D7}

theorem GlobalTheory.FinPl.PsiUnit.entry_line {V V₀ : HSp D} {ρ : ℕ} (dV : HypDec V V₀ ρ) {LV : Lat V} {LV₀ : Lat V₀} {P : Pl D → Prop} {v : Pl D}
    (hv : P v) (hm : MonoAt dV LV LV₀ v) {t : GL (Fin ρ) (AE D)} (ht : InK V LV P (dV.levi t)) (i j : Fin ρ) (a : AE D)
    (ha : colMul dV.jX j a ∈ latV V LV (· = v)) : colMul dV.jX i (idem D (· = v) * t.1 i j * a) ∈ latV V LV (· = v) := by sorry
