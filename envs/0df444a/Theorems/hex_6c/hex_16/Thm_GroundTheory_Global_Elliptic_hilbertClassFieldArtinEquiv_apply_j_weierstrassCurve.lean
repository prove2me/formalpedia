-- Prove2me | Theorems.hex_6c.hex_16.Thm_GroundTheory_Global_Elliptic_hilbertClassFieldArtinEquiv_apply_j_weierstrassCurve
-- name    : GroundTheory.Global.Elliptic.hilbertClassFieldArtinEquiv_apply_j_weierstrassCurve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:29.059818+00:00
-- url     : https://prove2.me/theorems/6c163f90-4f5e-587d-83d1-af42a6c3e7d8
-- title:
--   Elliptic: hilbert Class Field Artin Equiv apply j weierstrass Curve
-- statement:
--   The Elliptic construction uses the hilbert Class Field Artin Equiv apply j weierstrass Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean#L94-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean#L94-L108

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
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
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]

theorem GroundTheory.Global.Elliptic.hilbertClassFieldArtinEquiv_apply_j_weierstrassCurve (Λ Λ' : PeriodPair)
    (hΛ : latticeEnd Λ = cmRing (algebraMap K ℂ)) (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : Λ'.lattice = idealLattice (algebraMap K ℂ) ↑𝔞⁻¹ * Λ.lattice) :
    ((hilbertClassFieldArtinEquiv K ℂ (ClassGroup.mk K 𝔞)
        ⟨(weierstrassCurve Λ).j, j_weierstrassCurve_mem_hilbertClassField hK Λ hΛ⟩ :
        hilbertClassField K ℂ) : ℂ) = (weierstrassCurve Λ').j := by sorry
