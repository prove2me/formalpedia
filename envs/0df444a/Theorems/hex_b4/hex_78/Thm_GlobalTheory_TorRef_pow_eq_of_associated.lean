-- Prove2me | Theorems.hex_b4.hex_78.Thm_GlobalTheory_TorRef_pow_eq_of_associated
-- name    : GlobalTheory.TorRef.pow_eq_of_associated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:09.062656+00:00
-- url     : https://prove2.me/theorems/b478f2cb-8c25-5109-b2b1-a2233e8a3edd
-- title:
--   Tor Ref: pow eq of associated
-- statement:
--   The Tor Ref construction uses the pow eq of associated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FineDataOfCone.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FineDataOfCone.lean#L13-L16

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvrStatement
import Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfValuationLeAllDvrStatement
import Definitions.hex_43.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef

theorem GlobalTheory.TorRef.pow_eq_of_associated {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {n m : ℕ}
    (h : Associated (ϖ ^ n) (ϖ ^ m)) : n = m := by sorry
