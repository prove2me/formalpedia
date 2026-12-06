-- Prove2me | Theorems.hex_d4.hex_c4.Thm_GlobalTheory_ThetaNormal_thetaNZ_of_polAt
-- name    : GlobalTheory.ThetaNormal.thetaNZ_of_polAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:23.407565+00:00
-- url     : https://prove2.me/theorems/d4c4bef1-9ac2-5c9c-abae-7f7691a7eafa
-- title:
--   Theta Normal: theta NZ of pol At
-- statement:
--   The Theta Normal construction uses the theta NZ of pol At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaNZOfPolAt.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaNZOfPolAt.lean#L21-L34

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVGenericFibreOfTriple
import Definitions.hex_5a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalBundleOfSymmetricSemiAbelian
import Definitions.hex_3f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalPrime
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfPolarisedGenericFibreStatement
import Definitions.hex_f6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianGenericFibrePolarizationIsoStatement
import Definitions.hex_65.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroOnClosedFibreCompleteLocalStatement
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNZOfPolAt
import Theorems.hex_11.hex_3e.Thm_GlobalTheory_ThetaDvr_thetaNZ_of_polAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ThetaNormal

theorem GlobalTheory.ThetaNormal.thetaNZ_of_polAt : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.LN.admitted R (IsLocalRing.maximalIdeal R) → ∀ (t : SAB H (Sp R)), GlobalTheory.LN.PolAt t (jK R) → GlobalTheory.LN.SplitOver t.G (IsLocalRing.maximalIdeal R) → GlobalTheory.LN.ThetaNZ t.G t.PP.L := by sorry
