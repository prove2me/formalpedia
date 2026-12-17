-- Prove2me | Theorems.hex_69.hex_33.Thm_GlobalTheory_ShFam_GalCarry_LnPushProof_lnPush
-- name    : GlobalTheory.ShFam.GalCarry.LnPushProof.lnPush
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:37.574599+00:00
-- url     : https://prove2.me/theorems/693366a8-35ec-5013-8a2f-335e1eb5b0d4
-- title:
--   Ln Push Proof: ln Push
-- statement:
--   The Ln Push Proof construction uses the ln Push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedLogPushforward.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedLogPushforward.lean#L47-L75

import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_6d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTangentOfUniqueIntegralLift
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrNormPush
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_98.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedLogPushforward
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open Formalism.MainNotions.DIV.Cons (intO)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.LnPushProof
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ShFam.GalCarry.LnPushProof.lnPush : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F))
    (T : Tw Z), T.LnPush := by sorry
