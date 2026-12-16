-- Prove2me | Theorems.hex_52.hex_ae.Thm_GlobalTheory_Mum_TraitWit_selfUnif
-- name    : GlobalTheory.Mum.TraitWit.selfUnif
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:32:56.816287+00:00
-- url     : https://prove2.me/theorems/52ae37af-116e-5914-bf22-aecb490ce95d
-- title:
--   Trait Wit: self Unif
-- statement:
--   The Trait Wit construction uses the self Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProjOverWeierstrass.lean#L207-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProjOverWeierstrass.lean#L207-L224

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum
attribute [instance] UCover.grp UCover.comm
attribute [instance] Secs.grp
open GlobalTheory.Mum.TraitWit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem GlobalTheory.Mum.TraitWit.selfUnif {W : Type} [CommRing W] [IsDomain W] [IsLocalRing W] (hW : GlobalTheory.LN.CDvr W) (P : PolAV (Sp W)) :
    ∃ (D : DegData W (maximalIdeal W)) (A : PolAV (Sp (FractionRing W))) (U : Unif (maximalIdeal W) D A P.A), U.LG.L = P.L := by sorry
