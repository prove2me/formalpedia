-- Prove2me | Theorems.hex_a7.hex_56.Thm_GlobalTheory_ExpUniqCh0_incl_apply
-- name    : GlobalTheory.ExpUniqCh0.incl_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:16:17.853525+00:00
-- url     : https://prove2.me/theorems/a756870e-b25d-5a51-a9b2-5dabf02b13ab
-- title:
--   Exp Uniq Ch0: incl apply
-- statement:
--   The Exp Uniq Ch0 construction uses the incl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulCoeEqZero.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulCoeEqZero.lean#L40-L40

import Mathlib
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoeIntEmbEmbP
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpUniqCh0
variable {S A : Type} [CommRing S] [CommRing A] [Algebra S A] (J : Ideal A) [Module Sᵐᵒᵖ J] [IsCentralScalar S J]

theorem GlobalTheory.ExpUniqCh0.incl_apply (hJ : J ^ 2 = ⊥) (x : TrivSqZeroExt S J) : incl J hJ x = algebraMap S A x.fst + (x.snd : A) := by sorry
