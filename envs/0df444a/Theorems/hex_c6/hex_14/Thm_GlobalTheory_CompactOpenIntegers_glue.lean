-- Prove2me | Theorems.hex_c6.hex_14.Thm_GlobalTheory_CompactOpenIntegers_glue
-- name    : GlobalTheory.CompactOpenIntegers.glue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:24:31.79478+00:00
-- url     : https://prove2.me/theorems/c6148a77-15cb-5b93-8326-7e235d1a9ecf
-- title:
--   Compact Open Integers: glue
-- statement:
--   The Compact Open Integers construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L114-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L114-L170

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_60.hex_ba.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_dec
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.CompactOpenIntegers.glue [IsTopologicalGroup G] {p q r : G →* G} (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    {Γ P Q R K J L : Subgroup G} (hΓ : Γ.Normal) (hP : P ≤ Γ) (hQ : Q ≤ Γ) (hR : R ≤ Γ)
    (mp : ∀ g, p g ∈ P) (mq : ∀ g, q g ∈ Q) (mr : ∀ g, r g ∈ R)
    (eP : ∀ g ∈ P, p g = g ∧ q g = 1 ∧ r g = 1) (eQ : ∀ g ∈ Q, p g = 1 ∧ q g = g ∧ r g = 1)
    (eR : ∀ g ∈ R, p g = 1 ∧ q g = 1 ∧ r g = g) (dec : ∀ g ∈ Γ, p g * q g * r g = g)
    (lK : K ≤ P) (cK : IsCompact (K : Set G)) (oK : IsOpen (K.subgroupOf P : Set P))
    (lJ : J ≤ Q) (cJ : IsCompact (J : Set G)) (oJ : IsOpen (J.subgroupOf Q : Set Q))
    (lL : L ≤ R) (cL : IsCompact (L : Set G)) (oL : IsOpen (L.subgroupOf R : Set R)) (b : G) :
    ∃ M ≤ Γ, IsCompact (M : Set G) ∧ IsOpen (M.subgroupOf Γ : Set Γ) ∧
      ∀ k, k ∈ M ↔ ∃ κ x y, κ ∈ K ∧ x ∈ J ∧ y ∈ L ∧ k = b⁻¹ * (κ * x * y) * b := by sorry
