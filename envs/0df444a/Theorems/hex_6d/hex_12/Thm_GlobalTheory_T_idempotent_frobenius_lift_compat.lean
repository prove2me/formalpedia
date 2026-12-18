-- Prove2me | Theorems.hex_6d.hex_12.Thm_GlobalTheory_T_idempotent_frobenius_lift_compat
-- name    : GlobalTheory.T.idempotent_frobenius_lift_compat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:53:01.277198+00:00
-- url     : https://prove2.me/theorems/6d122e2d-a60d-5418-b847-40e4551684aa
-- title:
--   T: idempotent frobenius lift compat
-- statement:
--   The T construction uses the idempotent frobenius lift compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentFrobeniusLiftCompatStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentFrobeniusLiftCompatStatement.lean#L20-L21

import Mathlib
import Definitions.hex_34.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFrobeniusLiftCompat
import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_0d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentFrobeniusLiftCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idempotent_frobenius_lift_compat : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] {B : Vert.Model O} {Λ : Type} [CommRing Λ] (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) {n : ℕ} (c c' : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ) (hc : ∀ k, ∃ v : Γ(B.X, ⊤), c' k = c k ^ p + p * v) (hidem : ∀ M : AM B Λ, IsAdd M → eA M c a ≫ eA M c a = eA M c a) (M : AM B Λ) (hM : IsAdd M), Nonempty ((partF c' a).obj (frobA p h M) ≅ (frobFun p h).obj ((partF c a).obj M)) := by sorry
