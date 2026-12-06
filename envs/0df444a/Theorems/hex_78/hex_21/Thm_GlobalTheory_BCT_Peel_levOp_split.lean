-- Prove2me | Theorems.hex_78.hex_21.Thm_GlobalTheory_BCT_Peel_levOp_split
-- name    : GlobalTheory.BCT.Peel.levOp_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:40.975482+00:00
-- url     : https://prove2.me/theorems/7821bc97-d583-555f-b41b-1e2b1ab9de8a
-- title:
--   Peel: lev Op split
-- statement:
--   The Peel construction uses the lev Op split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L246-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrOnOfNotFinite.lean#L246-L289

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (ι : H →* G) (r : G →* H) (hr : ∀ h, r (ι h) = h) (hc : ∀ x ∈ r.ker, ∀ h, Commute x (ι h))
  {U : Subgroup G} {K : Subgroup H} (hK1 : ∀ k ∈ K, ι k ∈ U) (hK2 : ∀ k ∈ U, r k ∈ K)
include hr hc hK1 hK2

theorem GlobalTheory.BCT.Peel.levOp_split (ρ : Representation ℂ G V) (U₀ : Subgroup G) (K₀ : Subgroup H) (h0 : K.relIndex K₀ ≠ 0)
    (F : G → ℂ) (a : H → ℂ) (b : r.ker → ℂ) (hF : ∀ h (x : r.ker), F (ι h * x) = a h * b x)
    (hFr : ∀ k ∈ U, ∀ x, F (x * k) = F x) (har : ∀ k ∈ K, ∀ x, a (x * k) = a x)
    (hbr : ∀ k ∈ U.subgroupOf r.ker, ∀ x, b (x * k) = b x)
    (ha : {q : H ⧸ K | a q.out ≠ 0}.Finite) (hb : {q : r.ker ⧸ U.subgroupOf r.ker | b q.out ≠ 0}.Finite)
    (v : V) (hv : v ∈ fixed ρ U) :
    levOp ρ U₀ U F LinearMap.id v = levOp (ρ.comp ι) K₀ K a LinearMap.id
      ((((U.relIndex U₀ : ℕ) : ℂ)⁻¹ * (K.relIndex K₀ : ℕ)) •
        levOp (ρ.comp r.ker.subtype) (U.subgroupOf r.ker) (U.subgroupOf r.ker) b LinearMap.id v) := by sorry
