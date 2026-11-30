-- Prove2me | Theorems.hex_6a.hex_bf.Thm_CrystallineSemistableComparison_Pb_biInf_preimage
-- name    : CrystallineSemistableComparison.Pb.biInf_preimage
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:00:09.818132+00:00
-- url     : https://prove2.me/theorems/6abf037c-6e5e-5302-be2e-59728847694a
-- title:
--   Pb: bi Inf preimage
-- statement:
--   The Pb construction uses the bi Inf preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAffineOpenPreimage.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/IsAffineOpenPreimage.lean#L20-L31

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_60.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenEvalSurjectiveStatement
import Definitions.hex_cd.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpensCoverOfFiniteStatement
import Definitions.hex_c9.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineOpenFiniteTypeStatement
import Definitions.hex_b5.hex_dc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsAffineOpenPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N)

theorem CrystallineSemistableComparison.Pb.biInf_preimage {m : ℕ} (y : Fin m → MvPolynomial (Fin (N + 1)) K) (S : Finset (Fin m)) :
    ⨅ k ∈ S, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k) = i ⁻¹ᵁ Proj.basicOpen (grK K N) (yS y S) := by sorry
