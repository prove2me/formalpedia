-- Prove2me | Theorems.hex_80.hex_28.Thm_GlobalTheory_T_root_of_p_divisibility_normal_model
-- name    : GlobalTheory.T.root_of_p_divisibility_normal_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:00.076606+00:00
-- url     : https://prove2.me/theorems/80284d6f-b5c1-56f1-a983-3a8fad7a4f23
-- title:
--   T: root of p divisibility normal model
-- statement:
--   The T construction uses the root of p divisibility normal model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootOfPDivisibilityNormalModelStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootOfPDivisibilityNormalModelStatement.lean#L20-L21

import Mathlib
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfPDivisibilityNormalModel
import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_7f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfPDivisibilityNormalModelStatement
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

theorem GlobalTheory.T.root_of_p_divisibility_normal_model : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] {B : Vert.Model O} (hB : GlobalTheory.IsNormalScheme B.X) (g γ : Γ(B.X, ⊤)) (m : ℕ) (hg : IsRootOfP p g p) (hγ : IsRootOfP p γ (p ^ (m + 1))), ∃ c : Γ(B.X, ⊤), g = γ ^ p ^ m * c := by sorry
