-- Prove2me | Theorems.hex_53.hex_21.Thm_LateralTheory_E_NonconstantLift_dim_contra
-- name    : LateralTheory.E.NonconstantLift.dim_contra
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:59.571709+00:00
-- url     : https://prove2.me/theorems/5321831c-5e4c-5502-a9dc-4b4e42ab04f3
-- title:
--   Nonconstant Lift: dim contra
-- statement:
--   The Nonconstant Lift construction uses the dim contra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLiftNonconstOf.lean#L79-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLiftNonconstOf.lean#L79-L104

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_16.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafLiftNonconstOf
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.NonconstantLift

theorem LateralTheory.E.NonconstantLift.dim_contra {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Sp k) [IsProper p]
    {Ω : Type} [Field Ω] [Algebra k Ω]
    (hdim : ∀ R : Subalgebra k Ω, R.FG → ringKrullDim R < topologicalKrullDim X) (φ : Sp Ω ⟶ X)
    (hφ : φ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hη : ∀ z, φ z = genericPoint X) : False := by sorry
