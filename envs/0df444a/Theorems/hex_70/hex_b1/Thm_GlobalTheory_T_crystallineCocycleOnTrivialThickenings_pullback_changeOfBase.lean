-- Prove2me | Theorems.hex_70.hex_b1.Thm_GlobalTheory_T_crystallineCocycleOnTrivialThickenings_pullback_changeOfBase
-- name    : GlobalTheory.T.crystallineCocycleOnTrivialThickenings_pullback_changeOfBase
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:03:36.235038+00:00
-- url     : https://prove2.me/theorems/70b10af0-c144-5a53-913f-bd5fa7749d1d
-- title:
--   T: crystalline Cocycle On Trivial Thickenings pullback change Of Base
-- statement:
--   The T construction uses the crystalline Cocycle On Trivial Thickenings pullback change Of Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCocycleOnTrivialThickeningsPullbackChStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCocycleOnTrivialThickeningsPullbackChStatement.lean#L13-L14

import Mathlib
import Definitions.hex_92.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnTrivialThickeningsPullbackCh
import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleOnTrivialThickeningsPullbackChStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.crystallineCocycleOnTrivialThickenings_pullback_changeOfBase : ∀ (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (X : Over (Sp R)) (X' : Over (Sp R')) (q : X'.left ⟶ X.left) (w : q ≫ X.hom = X'.hom ≫ spMap σ) (m : IsMor (dp0 R) (X.hom ≫ 𝟙 _) (dp0 R') (X'.hom ≫ 𝟙 _) σ q) (f : Z1 (O (dp0 R) (X.hom ≫ 𝟙 _))), fv (m.coef.pullbackOneCocycle f) = bcPull w (fv f) := by sorry
