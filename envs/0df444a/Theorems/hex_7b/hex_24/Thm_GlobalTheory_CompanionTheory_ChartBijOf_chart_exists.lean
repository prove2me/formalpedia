-- Prove2me | Theorems.hex_7b.hex_24.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_exists
-- name    : GlobalTheory.CompanionTheory.ChartBijOf.chart_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:19:20.208878+00:00
-- url     : https://prove2.me/theorems/7b241c36-ed11-5547-8825-b03fc5f01117
-- title:
--   Chart Bij Of: chart exists
-- statement:
--   The Chart Bij Of construction uses the chart exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L272-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean#L272-L341

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_09.hex_46.Thm_GlobalTheory_CompanionTheory_ChartAlg_chart_exists
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.CompanionTheory.ChartBijOf.chart_exists (K : Type) [Field K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z)
    (π : Y ⟶ Z) (d : ℕ) (V : Z.Opens) (c : BChart q i π d V) :
    ∃ (C : ChartRings K (Sec q V) c.n d) (b : ∀ S : Finset (Fin d), S.Nonempty → (C.R S ≃ₐ[K] Sec (π ≫ q) (S.inf c.C))),
      (∀ (S T : Finset (Fin d)) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (y : C.R S),
        b T hT (C.res h y) = rs (Finset.inf_mono h) (b S hS y)) ∧
      (∀ (T : Finset (Fin d)) (hT : T.Nonempty) (g : Sec q V),
        b T hT (C.res (Finset.empty_subset T) (C.base.symm g)) = (π.appLE V (T.inf c.C) (inf_le_pre c hT)).hom g) ∧
      (∀ j, C.t j = c.t j) := by sorry
