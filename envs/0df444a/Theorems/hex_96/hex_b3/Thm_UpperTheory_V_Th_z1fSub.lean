-- Prove2me | Theorems.hex_96.hex_b3.Thm_UpperTheory_V_Th_z1fSub
-- name    : UpperTheory.V.Th.z1fSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:23:21.617616+00:00
-- url     : https://prove2.me/theorems/96b3e2d1-b529-52b2-adad-08032cc098c2
-- title:
--   Th: z1f Sub
-- statement:
--   The Th construction uses the z1f Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/ContinuousSubActions/ContActionSub.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/ContinuousSubActions/ContActionSub.lean#L83-L100

import Definitions.hex_7f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_FreeFlag
import Definitions.hex_5f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MatrixExtendByZeroApply
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_d8.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_ContinuousSubActions_ContActionSub
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_dc.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx5_finiteCocycles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology UpperTheory.V UpperTheory.V.Loc
open UpperTheory.V.Th.BkSub

theorem UpperTheory.V.Th.z1fSub :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {A : Type} [Field A] [Algebra ℚ_[l] A] [Module.Finite ℚ_[l] A] [TopologicalSpace A] [IsModuleTopology ℚ_[l] A] [IsTopologicalRing A] {V : Type} [AddCommGroup V] [Module A V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] {V' : Type} [AddCommGroup V'] [Module A V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] A V'] [FiniteDimensional ℚ_[l] V'] [TopologicalSpace V'] [IsModuleTopology ℚ_[l] V'] [IsTopologicalAddGroup V'] [ContinuousConstSMul A V'] (ρ : Representation A G V) (ρ' : Representation A G V'), ContAction ρ → ContAction ρ' → ∀ f : V →ₗ[A] V', (∀ g x, f (ρ g x) = ρ' g (f x)) → Function.Injective f → ∀ (H : Subgroup G) [H.Normal], IsOpen (H : Set G) → CrOn φ ρ' H → ∀ c ∈ Z1 ρ, (fun g => f (c g)) ∈ UpperTheory.V.Loc.finiteCocycles φ ρ' → c ∈ UpperTheory.V.Loc.finiteCocycles φ ρ := by sorry
