-- Prove2me | Theorems.hex_69.hex_f8.Thm_GlobalTheory_HomWtBd_bddAbove_of_ext
-- name    : GlobalTheory.HomWtBd.bddAbove_of_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:23.108206+00:00
-- url     : https://prove2.me/theorems/69f81c63-5fb4-5018-8cc1-26f0545b2d6f
-- title:
--   Hom Wt Bd: bdd Above of ext
-- statement:
--   The Hom Wt Bd construction uses the bdd Above of ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeStatement.lean#L27-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeStatement.lean#L27-L80

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_d8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionStatementStatement
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentMetricFromSectionStatement
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
open GlobalTheory GlobalTheory.HomWtBd

theorem GlobalTheory.HomWtBd.bddAbove_of_ext (hE : Extension) {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : FinHolAtlas e X) (Z : Set X) (hZc : IsClosed Z) (r : X → ℝ) (L : LocPot X) (s : X → X → ℂ)
    (hB : IsBdSec A Z r L s) {n : ℕ} (W : Fin n → Set X) (hW : IsSNC A L s (fun _ => 1) W) (Θ : LocPot X)
    (hΘ : IsPotential A Θ) (f : X → ℝ) (hf : A.SmoothOn Zᶜ f) (hpsh : PshOff A Z (Θ + LocPot.ofFun f)) (K : ℝ)
    (hK : ∀ x, x ∉ Z → f x ≤ K * Real.log (r x)) : ∃ B : ℝ, ∀ x, x ∉ Z → f x ≤ B := by sorry
