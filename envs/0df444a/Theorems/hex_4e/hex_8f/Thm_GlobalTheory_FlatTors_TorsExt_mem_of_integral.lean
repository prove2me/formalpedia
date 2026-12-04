-- Prove2me | Theorems.hex_4e.hex_8f.Thm_GlobalTheory_FlatTors_TorsExt_mem_of_integral
-- name    : GlobalTheory.FlatTors.TorsExt.mem_of_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:42.582724+00:00
-- url     : https://prove2.me/theorems/4e8f2b23-53e2-5a7d-913c-711254257557
-- title:
--   Tors Ext: mem of integral
-- statement:
--   The Tors Ext construction uses the mem of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionDescentFiniteEtaleCover.lean#L17-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionDescentFiniteEtaleCover.lean#L17-L56

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCover
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsExt

theorem GlobalTheory.FlatTors.TorsExt.mem_of_integral (S K F B : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Field K] [Algebra S K]
    [IsFractionRing S K] [Field F] [Algebra S F] [Algebra K F] [IsScalarTower S K F] [CommRing B] [Algebra S B]
    [Module.Finite S B] [Module.Projective S B] (c : K ⊗[S] B) (w : integralClosure S F ⊗[S] B)
    (h : Algebra.TensorProduct.map (IsScalarTower.toAlgHom S K F) (AlgHom.id S B) c =
      Algebra.TensorProduct.map (integralClosure S F).val (AlgHom.id S B) w) :
    ∃ b : B, c = (1 : K) ⊗ₜ[S] b := by sorry
