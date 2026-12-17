-- Prove2me | Theorems.hex_c7.hex_da.Thm_GlobalTheory_HxUniq_coeff_eq_zero
-- name    : GlobalTheory.HxUniq.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:14.613022+00:00
-- url     : https://prove2.me/theorems/c7da9c3e-45fd-5cd5-9f44-ba5e02d34539
-- title:
--   Hx Uniq: coeff eq zero
-- statement:
--   The Hx Uniq construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudExtensionInvariantFieldCoeffsUnique.lean#L55-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudExtensionInvariantFieldCoeffsUnique.lean#L55-L76

import Mathlib
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieBasisCoeffsOfDerivationAffineOpen
import Definitions.hex_dd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieBasisDualPointsOfTangentModuleBasis
import Definitions.hex_12.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueAtInvariantFieldTranslateSqZero
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_c8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudExtensionInvariantFieldCoeffsUnique
import Theorems.hex_1d.hex_54.Thm_GlobalTheory_KS_Kunneth_rsT_self
import Theorems.hex_e2.hex_12.Thm_GlobalTheory_KS_Square_rsT_self
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_KS_eq_of_rsT_eq
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_KS_rsT_self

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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.HxUniq
open GlobalTheory.KS (rsT_self eq_of_rsT_eq)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.HxUniq.coeff_eq_zero [Smooth G.hom] {n : ℕ} (v : Module.Basis (Fin n) R (TanM (𝟙 (Sp R)) G))
    (dd : Fin n → Fld G.left) (hd : ∀ a, IsInv G (v a) (dd a)) (W : G.left.Opens) (c : Fin n → Γ(G.left, W))
    (hc : ∀ Wo : G.left.Opens, Wo ≤ W → ∀ f, ∑ a, rsT (c a) Wo * dd a Wo f = 0) (a : Fin n) : c a = 0 := by sorry
