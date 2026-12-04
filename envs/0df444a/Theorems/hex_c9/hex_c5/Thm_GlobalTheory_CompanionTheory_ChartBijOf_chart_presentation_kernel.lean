-- Prove2me | Theorems.hex_c9.hex_c5.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_presentation_kernel
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.chart_presentation_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:19:19.771947+00:00
-- url     : https://prove2.me/theorems/c9c586ee-b792-54d0-b7e1-218ba2d90327
-- title:
--   Chart Bij Of: chart presentation kernel
-- statement:
--   The Chart Bij Of construction uses the chart presentation kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L151-L157

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}

theorem GlobalTheory.CompanionTheory.ChartBijOf.chart_presentation_kernel (c : BChart q i π d V) (k : Fin d) (D : Y.Opens) (e : D = c.C k) (hle : D ≤ π ⁻¹ᵁ V) (hu : D ≤ c.C k) :
    Function.Surjective (MvPolynomial.eval₂Hom (π.appLE V D hle).hom fun j => rs hu (c.u k j)) ∧
    RingHom.ker (MvPolynomial.eval₂Hom (π.appLE V D hle).hom fun j => rs hu (c.u k j)) =
      Ideal.span (insert (MvPolynomial.X k - 1) (Set.range fun j => MvPolynomial.C (c.t j) - MvPolynomial.C (c.t k) * MvPolynomial.X j)) := by sorry
