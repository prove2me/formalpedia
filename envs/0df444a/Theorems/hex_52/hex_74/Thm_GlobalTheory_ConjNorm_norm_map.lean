-- Prove2me | Theorems.hex_52.hex_74.Thm_GlobalTheory_ConjNorm_norm_map
-- name    : GlobalTheory.ConjNorm.norm_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:02:22.686877+00:00
-- url     : https://prove2.me/theorems/5274dfad-56d8-525a-b6fa-72ec7d1613ca
-- title:
--   Conj Norm: norm map
-- statement:
--   The Conj Norm construction uses the norm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDvdNorm.lean#L29-L42

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_ea.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedPeriodAinfUnit
import Definitions.hex_2b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyClosureHomTiltField
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ConjNorm
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

theorem GlobalTheory.ConjNorm.norm_map {A' S' ι : Type*} [CommRing A'] [CommRing S'] [Algebra A' S'] [Fintype ι]
    (b : Module.Basis ι A S) (b' : Module.Basis ι A' S') (f : A →+* A') (F : S →+* S')
    (hf : ∀ a, F (algebraMap A S a) = algebraMap A' S' (f a)) (hb : ∀ i, F (b i) = b' i) (x : S) :
    Algebra.norm A' (F x) = f (Algebra.norm A x) := by sorry
