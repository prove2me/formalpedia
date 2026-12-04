-- Prove2me | Theorems.hex_d2.hex_3f.Thm_UpperTheory_V_Loc_borLift
-- name    : UpperTheory.V.Loc.borLift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:43.847484+00:00
-- url     : https://prove2.me/theorems/d23f6b00-192c-5ec6-a669-fe7df163ba1c
-- title:
--   Loc: bor Lift
-- statement:
--   The Loc construction uses the bor Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpBorLift.lean#L156-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/SpBorLift.lean#L156-L213

import Definitions.hex_71.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateRat
import Definitions.hex_26.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_MapRepApply
import Definitions.hex_4d.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpBorLift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc Topology
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Loc.SpBor

theorem UpperTheory.V.Loc.borLift (hP : LocalPublishedTheorems) {v l : ℕ} [Fact v.Prime] [Fact l.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ v) (hφ : IsOpenEmbedding φ)
    {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [TopologicalSpace B] [IsModuleTopology ℚ_[l] B]
    [IsTopologicalRing B]
    {B' : Type} [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [TopologicalSpace B']
    [IsModuleTopology ℚ_[l] B'] [IsTopologicalRing B']
    (p : B →ₐ[ℚ_[l]] B') (hp : Function.Surjective p) (α β u : G →* B) (hα : Continuous α) (hβ : Continuous β)
    (hu : Continuous u)
    (h0 : ∀ χ ∈ [α, β, α * β, α * α * β], ∃ g, IsUnit (χ g - algebraMap ℚ_[l] B ((cyc v l (φ g) : ℤ_[l]ˣ) : ℤ_[l])))
    (T' : G →* M4 B') (hT : ∀ i j, Continuous fun g => T' g i j) (hl : ∀ g i j, j < i → T' g i j = 0)
    (hd : ∀ g i, T' g i i = p (![α g * α g * β g * u g, α g * β g * u g, α g * u g, u g] i))
    (hG : ∀ g, ∃ ν, IsGSp ν (T' g)) :
    ∃ T : G →* M4 B, (∀ i j, Continuous fun g => T g i j) ∧ (∀ g i j, j < i → T g i j = 0) ∧
      (∀ g i, T g i i = ![α g * α g * β g * u g, α g * β g * u g, α g * u g, u g] i) ∧
      (∀ g, IsGSp (α g * α g * β g * u g * u g) (T g)) ∧ ∀ g, (T g).map p = T' g := by sorry
