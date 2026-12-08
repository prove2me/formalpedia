-- Prove2me | Theorems.hex_c1.hex_55.Thm_GlobalTheory_AdelicLimit_tendsto_of_agree
-- name    : GlobalTheory.AdelicLimit.tendsto_of_agree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:02:31.099023+00:00
-- url     : https://prove2.me/theorems/c155b732-e033-52c9-8b75-b795b867dea7
-- title:
--   Adelic Limit: tendsto of agree
-- statement:
--   The Adelic Limit construction uses the tendsto of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean#L136-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TendstoUnitaryAdelicPointsAgreeOnGrowingFinset.lean#L136-L161

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdelicLimit
set_option maxHeartbeats 800000

theorem GlobalTheory.AdelicLimit.tendsto_of_agree (D : D7) (S : HSp D) (κ : GA D S) (x : Finset (Pl D) → GA D S)
    (h1 : ∀ Fs i j, infPart D (Formalism.L2.Theta.mt S (x Fs) i j) = infPart D (Formalism.L2.Theta.mt S κ i j))
    (h2 : ∀ Fs, ∀ w ∈ Fs, ∀ i j, GlobalTheory.FinPl.compAt D w (Formalism.L2.Theta.mt S (x Fs) i j) =
      GlobalTheory.FinPl.compAt D w (Formalism.L2.Theta.mt S κ i j))
    (h3 : ∀ Fs w, w ∉ Fs → ∀ i j, GlobalTheory.FinPl.compAt D w (Formalism.L2.Theta.mt S (x Fs) i j) =
      GlobalTheory.FinPl.compAt D w ((1 : Matrix (Fin S.rank) (Fin S.rank) (AE D)) i j)) :
    Filter.Tendsto x Filter.atTop (nhds κ) := by sorry
