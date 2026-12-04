-- Prove2me | Theorems.hex_65.hex_6a.Thm_UpperTheory_V_Z_J_cupUnr
-- name    : UpperTheory.V.Z.J.cupUnr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:08:21.811176+00:00
-- url     : https://prove2.me/theorems/656a0c24-49d2-565f-8158-5d933aec8f20
-- title:
--   J: cup Unr
-- statement:
--   The J construction uses the cup Unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CupUnr.lean#L101-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/CupUnr.lean#L101-L135

import Definitions.hex_76.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CocycleTransportH1fSurjective
import Definitions.hex_26.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrField
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_d0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsIntBasis
import Definitions.hex_5a.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CharFil
import Definitions.hex_d7.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobFree
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobCyc
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_9b.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_CupUnr
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Topology UpperTheory.V UpperTheory.V.Loc
open TensorProduct Module

theorem UpperTheory.V.Z.J.cupUnr :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l), IsOpenEmbedding φ → ∀ {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E], ∀ κ ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep ((cycA l l E).comp φ)), ∃ u β : G → E, Continuous u ∧ Continuous β ∧ (∀ s s', u (s * s') = u s + u s') ∧ (∀ s, φ s ∈ Iq l → u s = 0) ∧ (∃ s, u s ≠ 0) ∧ ∀ s s', β (s * s') = β s + (cycA l l E (φ s) : E) * β s' - κ s * u s' := by sorry
