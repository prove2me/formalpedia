-- Prove2me | Theorems.hex_ab.hex_db.Thm_GlobalTheory_Mum_TraitWit_isAct_gauss
-- name    : GlobalTheory.Mum.TraitWit.isAct_gauss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:10.505371+00:00
-- url     : https://prove2.me/theorems/abdb49b6-b61b-50df-af21-98bdc735a4aa
-- title:
--   Trait Wit: is Act gauss
-- statement:
--   The Trait Wit construction uses the is Act gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProjOverWeierstrass.lean#L189-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProjOverWeierstrass.lean#L189-L200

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
open GlobalTheory.ToricData InhTate
variable {K : Type} [CommRing K] [IsDomain K] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

theorem GlobalTheory.Mum.TraitWit.isAct_gauss (u : (FractionRing K)ˣ) :
    ∃ (_ : Module GaussianInt (toricPre K (Fin 2 → ℤ) (tq (fun n : ℤ => u ^ (n ^ 2)) 1)).X)
      (o : (toricPre K (Fin 2 → ℤ) (tq (fun n : ℤ => u ^ (n ^ 2)) 1)).OAct GaussianInt),
      (toricTens (fun n : ℤ => u ^ (n ^ 2)) 1).IsAct o rho := by sorry
