-- Prove2me | Theorems.hex_ca.hex_bc.Thm_GlobalTheory_FlagAmple_BorelWeil_sum_smul_telescope
-- name    : GlobalTheory.FlagAmple.BorelWeil.sum_smul_telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:42:20.579641+00:00
-- url     : https://prove2.me/theorems/cabc7123-6f53-578e-b19f-6c993ca65c2e
-- title:
--   Borel Weil: sum smul telescope
-- statement:
--   The Borel Weil construction uses the sum smul telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DivisorDecompositionFlagSteps.lean#L14-L26

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.BorelWeil

theorem GlobalTheory.FlagAmple.BorelWeil.sum_smul_telescope {M : Type*} [AddCommGroup M] (f : ℕ → ℤ) (g : ℕ → M) (n : ℕ) :
    ∑ b ∈ Finset.range n, f b • g b =
      ∑ i ∈ Finset.Ico 1 n, (f i - f (i - 1)) • -(∑ a ∈ Finset.range i, g a) +
        f (n - 1) • ∑ a ∈ Finset.range n, g a := by sorry
