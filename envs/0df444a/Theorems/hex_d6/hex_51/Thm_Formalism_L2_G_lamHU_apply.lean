-- Prove2me | Theorems.hex_d6.hex_51.Thm_Formalism_L2_G_lamHU_apply
-- name    : Formalism.L2.G.lamHU_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:15.31913+00:00
-- url     : https://prove2.me/theorems/d6513e9e-be24-52f7-a605-32b8988d8198
-- title:
--   G: lam HU apply
-- statement:
--   The G construction uses the lam HU apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L64-L75

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) (v : HeightOneSpectrum (𝓞 F))
  (spl : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F) (fr : GL (Fin N) (v.adicCompletion F))

theorem Formalism.L2.G.lamHU_apply {Z : Type} [CommGroup Z] (H : Subgroup (GL (Fin N) (resV F v))) (lam : H →* Z) (x : HU σE J v spl fr H)
    (g : GL (Fin N) (v.adicCompletionIntegers F))
    (hg : redGL (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) g ∈ H)
    (hx : toFr v spl fr (x : GL (Fin N) (E ⊗[F] v.adicCompletion F)) =
      bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)) g) :
    lamHU σE J v spl fr H lam x = lam ⟨_, hg⟩ := by sorry
