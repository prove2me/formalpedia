-- Prove2me | Theorems.hex_66.hex_39.Thm_GlobalTheory_Poinc_exists_idealSheaf_comap_eq_of_approx
-- name    : GlobalTheory.Poinc.exists_idealSheaf_comap_eq_of_approx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:04:03.512484+00:00
-- url     : https://prove2.me/theorems/6639eb48-bf9d-533d-bb02-c87bb9b400d3
-- title:
--   Poinc: exists ideal Sheaf comap eq of approx
-- statement:
--   The Poinc construction uses the exists ideal Sheaf comap eq of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafPullbackEqDivisorOfApprox.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafPullbackEqDivisorOfApprox.lean#L16-L40

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffectiveCartierIdealSheafLeOfClosedPointsStatement
import Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMapIdealSheafOfForallDivLocalEquationStatement
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEquationMemComapMapIdealSheafNearPointStatement
import Definitions.hex_cf.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadRegularDivLocalEquationsProperFibreStatement
import Definitions.hex_3b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratesOfCloseLocalEquationClassicalPointStatement
import Definitions.hex_61.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChevalleyCorrectionOverProperFibreStatement
import Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApprox
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.exists_idealSheaf_comap_eq_of_approx : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M₁ M : RatModel o Ω) (π : M.Z ⟶ M₁.Z), M₁.IsHom M (AlgHom.id o Ω) π → IsProper π → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M₁.Z → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z → ∀ (U : M.Z.Opens) (D : EffCartierData M.Z), (U : Set M.Z).Nonempty → (∀ x ∈ D.idealSheaf.support, x ∉ U) → (∀ (z : M₁.Z), IsClosed ({z} : Set M₁.Z) → ∀ x : M.Z, π x = z → IsClosed ({x} : Set M.Z) → ∃ (p : ℕ) (_ : Fact p.Prime) (y₀ : Sp (OO p) ⟶ M.Z), M.Cen U x y₀ ∧ ∀ e : ℕ, ∃ F ∈ M₁.O z, (∀ f, EqAt M D x f → ‖M.val (gPt p ≫ y₀) F‖ = ‖M.val (gPt p ≫ y₀) f‖) ∧ ∀ (q : ℕ) [Fact q.Prime] (y : Sp (OO q) ⟶ M.Z), π (y (cPt q)) = z → Set.range (gPt q ≫ y) ⊆ U → ∀ f, EqAt M D (y (cPt q)) f → ‖M.val (gPt q ≫ y) F‖ ≤ ‖M.val (gPt q ≫ y) f‖ ∨ ∃ h, NonUnitAt M₁ z h ∧ ‖M.val (gPt q ≫ y) F‖ ≤ ‖M.val (gPt q ≫ y) h‖ ^ e) → ∃ J : M₁.Z.IdealSheafData, J.comap π = D.idealSheaf := by sorry
