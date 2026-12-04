-- Prove2me | Theorems.hex_4a.hex_22.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_cmRing_of_lattice_eq
-- name    : GroundTheory.Global.Elliptic.latticeEnd_eq_cmRing_of_lattice_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:15:32.427586+00:00
-- url     : https://prove2.me/theorems/4a22588a-5f5d-50f1-8908-50d5c65461f6
-- title:
--   Elliptic: lattice End eq cm Ring of lattice eq
-- statement:
--   The Elliptic construction uses the lattice End eq cm Ring of lattice eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremLattice.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremLattice.lean#L65-L68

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

theorem GroundTheory.Global.Elliptic.latticeEnd_eq_cmRing_of_lattice_eq {L : PeriodPair} {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : L.lattice = idealLattice σ₀ 𝔞) : latticeEnd L = cmRing σ₀ := by sorry
