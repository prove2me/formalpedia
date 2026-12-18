-- Prove2me | Theorems.hex_94.hex_23.Thm_GlobalTheory_UPoinc_AllTraits_evalZ_prop
-- name    : GlobalTheory.UPoinc.AllTraits.evalZ_prop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:17:54.045878+00:00
-- url     : https://prove2.me/theorems/9423607e-4be0-55bf-91a2-30f1c847f76d
-- title:
--   All Traits: eval Z prop
-- statement:
--   The All Traits construction uses the eval Z prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorOrdersAllTraitsOverModuli.lean#L104-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorOrdersAllTraitsOverModuli.lean#L104-L120

import Mathlib
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_f9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrWithProportionalValuations
import Definitions.hex_14.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTraitStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_83.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdealAlongStalkPointEqMap
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_45.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHomAdicCompletionExtend
import Definitions.hex_f9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongEqTopOfNotMemSupport
import Definitions.hex_08.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SharpOverIff
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryLocalPeriodsThetaModelStatement
import Definitions.hex_2b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughOpenOfStalkCompleteDvrStatement
import Definitions.hex_ec.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorOrdersAllTraitsOverModuli
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.AllTraits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.UPoinc.AllTraits.evalZ_prop {φ : InvFun (𝓞 E)} (hφ : IsPolFan H.bar (min Dw.p Dw.q) φ) (T T' : UTrait Xo c)
    (e : T.P.D.toPre.X ≃ₗ[𝓞 E] T'.P.D.toPre.X) (m s : ℕ) (he : ∀ a b, (m : ℤ) * T'.be (e a) (e b) = s * T.be a b) :
    (m : ℝ) * φ.evalZ T'.be = s * φ.evalZ T.be := by sorry
