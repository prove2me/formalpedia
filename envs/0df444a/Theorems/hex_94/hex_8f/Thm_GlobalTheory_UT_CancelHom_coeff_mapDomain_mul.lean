-- Prove2me | Theorems.hex_94.hex_8f.Thm_GlobalTheory_UT_CancelHom_coeff_mapDomain_mul
-- name    : GlobalTheory.UT.CancelHom.coeff_mapDomain_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:19:11.797101+00:00
-- url     : https://prove2.me/theorems/948f25b0-45c3-5fd0-8410-4cba93f5dd47
-- title:
--   Cancel Hom: coeff map Domain mul
-- statement:
--   The Cancel Hom construction uses the coeff map Domain mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedConvolutionCancelInjectiveLatticeHom.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuedConvolutionCancelInjectiveLatticeHom.lean#L16-L24

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_7a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMapDomainMul
import Definitions.hex_bc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedConvolutionCancelInjectiveLatticeHom
import Theorems.hex_cc.hex_7e.Thm_GlobalTheory_UT_coeff_mapDomain_mul
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.CancelHom
variable {F : Type} [Field F] {v : AddValuation F (WithTop ℚ)}

theorem GlobalTheory.UT.CancelHom.coeff_mapDomain_mul {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (h : X' →+ X)
    (a : AddMonoidAlgebra F X') (c : AddMonoidAlgebra F X)
    (T : Finset X') (hT : a.coeff.support ⊆ T) (α : X) :
    (AddMonoidAlgebra.mapDomainRingHom F h a * c).coeff α = ∑ χ ∈ T, a.coeff χ * c.coeff (α - h χ) := by sorry
