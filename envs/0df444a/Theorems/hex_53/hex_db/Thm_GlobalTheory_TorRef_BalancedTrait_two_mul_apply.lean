-- Prove2me | Theorems.hex_53.hex_db.Thm_GlobalTheory_TorRef_BalancedTrait_two_mul_apply
-- name    : GlobalTheory.TorRef.BalancedTrait.two_mul_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:44:37.439144+00:00
-- url     : https://prove2.me/theorems/53db685a-6909-5703-a018-b47089286bcc
-- title:
--   Balanced Trait: two mul apply
-- statement:
--   The Balanced Trait construction uses the two mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalOrderBoundaryFormEq.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalOrderBoundaryFormEq.lean#L30-L33

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_99.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.BalancedTrait

theorem GlobalTheory.TorRef.BalancedTrait.two_mul_apply {X : Type} [AddCommGroup X] (be : LinearMap.BilinForm ℤ X) (hs : ∀ y z, be y z = be z y)
    (y z : X) : 2 * be y z = be (y + z) (y + z) - be y y - be z z := by sorry
