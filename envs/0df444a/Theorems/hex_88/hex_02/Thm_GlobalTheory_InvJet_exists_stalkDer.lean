-- Prove2me | Theorems.hex_88.hex_02.Thm_GlobalTheory_InvJet_exists_stalkDer
-- name    : GlobalTheory.InvJet.exists_stalkDer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:15:07.051286+00:00
-- url     : https://prove2.me/theorems/880209b0-ccfd-598b-af57-4ffead8bd2ea
-- title:
--   Inv Jet: exists stalk Der
-- statement:
--   The Inv Jet construction uses the exists stalk Der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfInvariantDerivativesVanishSemiAbelian.lean#L88-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfInvariantDerivativesVanishSemiAbelian.lean#L88-L138

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_ac.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkDerivationMemSpanInvariantSemiAbelianStatement
import Definitions.hex_4e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendingCotangentFormStatement
import Definitions.hex_a7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvariantDerivativesVanishSemiAbelian
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.InvJet.exists_stalkDer (Z : Scheme) (d : Fld Z) (hd : IsField ⊤ d) (z : Z) :
    ∃ D : Z.presheaf.stalk z → Z.presheaf.stalk z,
      (∀ u w, D (u + w) = D u + D w) ∧ (∀ u w, D (u * w) = u * D w + w * D u) ∧
      ∀ (W : Z.Opens) (h : z ∈ W) (g : Γ(Z, W)),
        D (Z.presheaf.germ W z h g) = Z.presheaf.germ W z h (d W g) := by sorry
