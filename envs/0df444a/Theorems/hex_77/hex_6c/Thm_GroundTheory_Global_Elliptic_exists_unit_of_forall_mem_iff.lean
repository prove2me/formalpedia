-- Prove2me | Theorems.hex_77.hex_6c.Thm_GroundTheory_Global_Elliptic_exists_unit_of_forall_mem_iff
-- name    : GroundTheory.Global.Elliptic.exists_unit_of_forall_mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:15:17.1717+00:00
-- url     : https://prove2.me/theorems/776ca1b9-6b2c-56d1-9d83-caf3baa38d48
-- title:
--   Elliptic: exists unit of forall mem iff
-- statement:
--   The Elliptic construction uses the exists unit of forall mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremLattice.lean#L72-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremLattice.lean#L72-L102

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Definitions.hex_8e.hex_76.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ) (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.exists_unit_of_forall_mem_iff (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {c : ℂ}
    (hc : ∀ z, z ∈ idealLattice σ₀ J ↔ c * z ∈ idealLattice σ₀ J) :
    ∃ ε : (𝓞 K)ˣ, c = σ₀ (algebraMap (𝓞 K) K ε) := by sorry
