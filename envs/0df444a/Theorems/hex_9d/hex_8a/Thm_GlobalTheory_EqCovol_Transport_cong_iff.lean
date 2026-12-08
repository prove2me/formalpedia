-- Prove2me | Theorems.hex_9d.hex_8a.Thm_GlobalTheory_EqCovol_Transport_cong_iff
-- name    : GlobalTheory.EqCovol.Transport.cong_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:09:57.127042+00:00
-- url     : https://prove2.me/theorems/9d8a0301-7f9a-5e0e-b7f6-fc3ff1d9c8a7
-- title:
--   Transport: cong iff
-- statement:
--   The Transport construction uses the cong iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransportSelfDualDataOneHermitianSpace.lean#L230-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransportSelfDualDataOneHermitianSpace.lean#L230-L238

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqOfRealUnitaryConj
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_8c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrStOfHasseNormSt
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_8b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransportSelfDualDataOneHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ENNReal Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.Transport
open GlobalTheory.CovolConj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
omit [IsCMField E] [NumberField E]

theorem GlobalTheory.EqCovol.Transport.cong_iff (P γ : GL (Fin r) E) (Λ Λ' : Submodule (𝓞 E) (Fin r → E)) (n : ℕ) :
    (∀ x ∈ latMap P Λ', ∃ y ∈ latMap P Λ, γ.1 *ᵥ x - x = n • y) ↔
      ∀ x ∈ Λ', ∃ y ∈ Λ, (P⁻¹ * γ * P).1 *ᵥ x - x = n • y := by sorry
