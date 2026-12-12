-- Prove2me | Theorems.hex_65.hex_be.Thm_GlobalTheory_PeriodLattice_exists_nsmul_mem
-- name    : GlobalTheory.PeriodLattice.exists_nsmul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:36:19.325961+00:00
-- url     : https://prove2.me/theorems/65be9183-414a-5c07-a416-f94c2681f02e
-- title:
--   Period Lattice: exists nsmul mem
-- statement:
--   The Period Lattice construction uses the exists nsmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeSpectrumDualEq.lean#L94-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeSpectrumDualEq.lean#L94-L141

import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ec.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualEq
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_GenusSelfDual_exists_nsmul_mem
import Theorems.hex_d4.hex_3f.Thm_GlobalTheory_IntegralMultipleClearDenominators_exists_nsmul_mem
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TvAdjust_exists_nsmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PeriodLattice

theorem GlobalTheory.PeriodLattice.exists_nsmul_mem {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] {g : ℕ} (L : AddSubgroup E)
    (ι : E →ₗ[ℚ] (Fin g → ℂ)) (hdim : Module.finrank ℚ E ≤ 2 * g)
    (hsp : Submodule.span ℝ (ι '' (L : Set E)) = ⊤) (x : E) : ∃ n : ℕ, 0 < n ∧ n • x ∈ L := by sorry
