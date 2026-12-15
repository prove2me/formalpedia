-- Prove2me | Theorems.hex_78.hex_df.Thm_P2M_GlobalTheory_PolArcExtend_spMap_jK__a5e4a5de1160
-- name    : P2M_GlobalTheory_PolArcExtend_spMap_jK__a5e4a5de1160
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:22.366725+00:00
-- url     : https://prove2.me/theorems/78dfb37a-8c7d-5f8c-8f9a-f4835a466a69
-- title:
--   P2 M Global Theory Pol Arc Extend sp Map j K  a5e4a5de1160: P2 M Global Theory Pol Arc Extend sp Map j K  a5e4a5de1160
-- statement:
--   The P2 M Global Theory Pol Arc Extend sp Map j K  a5e4a5de1160 construction uses the P2 M Global Theory Pol Arc Extend sp Map j K  a5e4a5de1160 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcTorus.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcTorus.lean#L24-L30

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_e8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormalStatement
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_18.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegrallyClosedPowerSeries
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriodStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcLimitStatement
import Definitions.hex_92.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcTorus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolArcExtend

theorem P2M_GlobalTheory_PolArcExtend_spMap_jK__a5e4a5de1160 {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {g : R →+* R'}
    {gam : FractionRing R →+* FractionRing R'} (h : ∀ r, gam (algebraMap R _ r) = algebraMap R' _ (g r)) :
    spMap gam ≫ Out.jK R = Out.jK R' ≫ spMap g := by sorry

alias «GlobalTheory».«PolArcExtend».«spMap_jK'» := P2M_GlobalTheory_PolArcExtend_spMap_jK__a5e4a5de1160
