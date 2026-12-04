-- Prove2me | Theorems.hex_4a.hex_31.Thm_GlobalTheory_NegVol_transport
-- name    : GlobalTheory.NegVol.transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:29.820342+00:00
-- url     : https://prove2.me/theorems/4a31f9c5-6b82-5504-8c29-88ff9aa4892d
-- title:
--   Neg Vol: transport
-- statement:
--   The Neg Vol construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeNegativeDefiniteEqOpposite.lean#L32-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/VolumeNegativeDefiniteEqOpposite.lean#L32-L49

import Mathlib
import Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NegGram
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryGroupNegFormCompatibleStatement
import Definitions.hex_77.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegDefiniteSelfDualStabilizerVolumeOneStatement
import Definitions.hex_b4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianSpaceOppositeFormSignatureConditionStatement
import Definitions.hex_cf.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeStabilizerDoubleCosetsClassRestMassStatement
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeNegativeDefiniteEqOpposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.NegVol
open Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold
variable {G G' : Type*} [Group G] [Group G'] (φ : G ≃* G') {Γ K : Subgroup G} {Γ' K' : Subgroup G'}
  (hΓ : ∀ h, h ∈ Γ ↔ φ h ∈ Γ') (hK : ∀ h, h ∈ K ↔ φ h ∈ K')
include hΓ hK

theorem GlobalTheory.NegVol.transport {ι : Type*} (g' : ι → G')
    (hcov : ∀ x : G', ∃ i, ∃ γ : Γ', ∃ k : K', x = (γ : G') * g' i * k)
    (hdisj : ∀ i j (γ γ' : Γ') (k k' : K'), (γ : G') * g' i * k = (γ' : G') * g' j * k' → i = j)
    (hfin : ∀ i, (stab Γ' K' (g' i)).Finite) :
    (∀ x : G, ∃ i, ∃ γ : Γ, ∃ k : K, x = (γ : G) * φ.symm (g' i) * k) ∧
    (∀ i j (γ γ' : Γ) (k k' : K), (γ : G) * φ.symm (g' i) * k = (γ' : G) * φ.symm (g' j) * k' → i = j) ∧
    (∀ i, (stab Γ K (φ.symm (g' i))).Finite) ∧
    (∀ i, Nat.card (stab Γ K (φ.symm (g' i))) = Nat.card (stab Γ' K' (g' i))) := by sorry
