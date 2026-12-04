-- Prove2me | Theorems.hex_a0.hex_d5.Thm_UpperTheory_V_Z_J_stepF
-- name    : UpperTheory.V.Z.J.stepF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:04:05.849405+00:00
-- url     : https://prove2.me/theorems/a0d5d806-5807-5b92-8038-292915b0211d
-- title:
--   J: step F
-- statement:
--   The J construction uses the step F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/TwoApply.lean#L122-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/TwoApply.lean#L122-L155

import Definitions.hex_5f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MatrixExtendByZeroApply
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_4f.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmHom
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_16.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fDescAvg
import Definitions.hex_13.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_TwoApply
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
open UpperTheory.V.Z.J.StepF

theorem UpperTheory.V.Z.J.stepF :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l), IsOpenEmbedding φ → ∀ {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] (t : G →* GL (Fin 3) E), Continuous (fun g => (t g : Matrix (Fin 3) (Fin 3) E)) → (∀ g i j, j < i → (t g : Matrix (Fin 3) (Fin 3) E) i j = 0) → ∀ (H : Subgroup G) [H.Normal], IsOpen (H : Set G) → CrOn φ (colRep t) H → ∀ i : Fin 2, (∀ g, (t g : Matrix (Fin 3) (Fin 3) E) i.castSucc i.castSucc = (cycA l l E (φ g) : E) * (t g : Matrix (Fin 3) (Fin 3) E) i.succ i.succ) → (fun g => (t g : Matrix (Fin 3) (Fin 3) E) i.castSucc i.succ * ((t g)⁻¹ : GL (Fin 3) E) i.succ i.succ) ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep ((cycA l l E).comp φ)) := by sorry
