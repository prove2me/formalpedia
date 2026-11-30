-- Prove2me | Theorems.hex_80.hex_33.Thm_Formalism_L2_G_lamQG_empty
-- name    : Formalism.L2.G.lamQG_empty
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:13.503481+00:00
-- url     : https://prove2.me/theorems/80334822-17d1-5de5-9c55-6a5d302de9bc
-- title:
--   G: lam QG empty
-- statement:
--   The G construction uses the lam QG empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/PsiZeroNontrivialCharacter.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/PsiZeroNontrivialCharacter.lean#L47-L51

import Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
import Definitions.hex_0a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_AtGLev
import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
    {σE : E →ₐ[F] E} {J : Matrix (Fin N) (Fin N) E} {gp : Fin 2 → ℕ}
    {splitG : ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp i : 𝓞 F) ∈ v.asIdeal →
      E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
    {Lb : Submodule (𝓞 E) (Fin N → E)}
    {Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F))} {k m t j : ℕ}
    {Z : Type} [CommGroup Z]

theorem Formalism.L2.G.lamQG_empty (lamQ : ∀ v, v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 F))) → (Uloc v →* Z)) (p : ℕ)
    (hQ : ∀ v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 F))), ((p : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    lamQG σE J Uloc ∅ lamQ p hQ = 1 := by sorry
