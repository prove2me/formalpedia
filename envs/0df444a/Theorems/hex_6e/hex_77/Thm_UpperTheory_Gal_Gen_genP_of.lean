-- Prove2me | Theorems.hex_6e.hex_77.Thm_UpperTheory_Gal_Gen_genP_of
-- name    : UpperTheory.Gal.Gen.genP_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:14.314242+00:00
-- url     : https://prove2.me/theorems/6e77f03e-aa09-5cc0-9714-d197325ba581
-- title:
--   Gen: gen P of
-- statement:
--   The Gen construction uses the gen P of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/OpOfSmul.lean#L77-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/OpOfSmul.lean#L77-L99

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
import Definitions.hex_ef.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicFormWeightLevelSmoothAtPlaceStatement
import Definitions.hex_a5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_OpOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}

theorem UpperTheory.Gal.Gen.genP_of (hT : ToPolyX) (hC : Combine) (hR : Restrict) (hD : DenseGen) (hO : TestOp) (hF : FrameOps) : GenP := by sorry
