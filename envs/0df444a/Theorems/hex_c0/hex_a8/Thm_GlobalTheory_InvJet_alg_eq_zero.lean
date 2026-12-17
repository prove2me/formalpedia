-- Prove2me | Theorems.hex_c0.hex_a8.Thm_GlobalTheory_InvJet_alg_eq_zero
-- name    : GlobalTheory.InvJet.alg_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:05:02.87748+00:00
-- url     : https://prove2.me/theorems/c0a879a5-cc76-5e4b-ab40-373d8fe0f6f8
-- title:
--   Inv Jet: alg eq zero
-- statement:
--   The Inv Jet construction uses the alg eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfInvariantDerivativesVanishSemiAbelian.lean#L18-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfInvariantDerivativesVanishSemiAbelian.lean#L18-L86

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_ac.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkDerivationMemSpanInvariantSemiAbelianStatement
import Definitions.hex_4e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendingCotangentFormStatement
import Definitions.hex_a7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvariantDerivativesVanishSemiAbelian
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.InvJet

theorem GlobalTheory.InvJet.alg_eq_zero (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (hk : ∀ k : ℕ, k ≠ 0 → IsUnit (k : B)) (n : ℕ) (D : Fin n → B → B)
    (hadd : ∀ a u w, D a (u + w) = D a u + D a w) (hmul : ∀ a u w, D a (u * w) = u * D a w + w * D a u)
    (e : Fin n → B) (he : ∀ a, e a ∈ maximalIdeal B)
    (hE : ∀ y ∈ maximalIdeal B, y - ∑ a, e a * D a y ∈ maximalIdeal B ^ 2)
    (f : B) (hf : ∀ l : List (Fin n), l.foldr (fun a g => D a g) f ∈ maximalIdeal B) : f = 0 := by sorry
