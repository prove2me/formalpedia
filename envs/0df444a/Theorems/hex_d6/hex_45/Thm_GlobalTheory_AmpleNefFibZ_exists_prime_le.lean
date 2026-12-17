-- Prove2me | Theorems.hex_d6.hex_45.Thm_GlobalTheory_AmpleNefFibZ_exists_prime_le
-- name    : GlobalTheory.AmpleNefFibZ.exists_prime_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:27:51.154253+00:00
-- url     : https://prove2.me/theorems/d6458745-f196-5b73-880b-0ab589570520
-- title:
--   Ample Nef Fib Z: exists prime le
-- statement:
--   The Ample Nef Fib Z construction uses the exists prime le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAmpleTensorOfNefFibresAmple.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAmpleTensorOfNefFibresAmple.lean#L22-L36

import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_6b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorNefAmpleFiniteFieldFibreStatement
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_1c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAmpleLBOfFibres
import Definitions.hex_33.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyGenericFibre
import Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleTensorOfNefFibresAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
open Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleNefFibZ

theorem GlobalTheory.AmpleNefFibZ.exists_prime_le (P : Ideal ℤ) [P.IsPrime] :
    ∃ l : ℕ, l.Prime ∧ ∀ r : ℤ, r ∉ Ideal.span {(l : ℤ)} → r ∉ P := by sorry
