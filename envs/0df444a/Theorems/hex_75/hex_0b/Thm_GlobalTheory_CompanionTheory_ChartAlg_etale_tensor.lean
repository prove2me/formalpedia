-- Prove2me | Theorems.hex_75.hex_0b.Thm_GlobalTheory_CompanionTheory_ChartAlg_etale_tensor
-- name    : GlobalTheory.CompanionTheory.ChartAlg.etale_tensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:02.503981+00:00
-- url     : https://prove2.me/theorems/750bd498-f523-4af4-ba4e-73ea21420dfb
-- title:
--   Chart Alg: etale tensor
-- statement:
--   The Chart Alg construction uses the etale tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L263-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L263-L305

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {O R G : Type} [CommRing O] [CommRing R] [CommRing G] [Algebra O R] [Algebra O G]

theorem GlobalTheory.CompanionTheory.ChartAlg.etale_tensor {d : ℕ} (t : Fin d → G)
    (h : (MvPolynomial.eval₂Hom (algebraMap O G) t : MvPolynomial (Fin d) O →+* G).Etale) :
    (MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[O] G)
      (fun i => (1 : R) ⊗ₜ[O] t i)).Etale := by sorry
