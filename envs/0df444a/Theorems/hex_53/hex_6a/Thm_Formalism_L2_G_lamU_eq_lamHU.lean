-- Prove2me | Theorems.hex_53.hex_6a.Thm_Formalism_L2_G_lamU_eq_lamHU
-- name    : Formalism.L2.G.lamU_eq_lamHU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:34:16.177136+00:00
-- url     : https://prove2.me/theorems/536ab6b0-0100-50fa-b295-598c5aaf9501
-- title:
--   G: lam U eq lam HU
-- statement:
--   The G construction uses the lam U eq lam HU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/LamHLocPrinc.lean#L86-L89

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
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

theorem Formalism.L2.G.lamU_eq_lamHU {Z : Type} [CommGroup Z] (a t : ℕ) (fixLast : Bool) (fc : ℕ) (ψ0 : AddChar (resV F v) Z)
    (χ : ℕ → (resV F v)ˣ →* Z) (Sd : Finset ℕ) (nb : ℕ) :
    lamU σE J v spl fr a t fixLast fc ψ0 χ Sd nb =
      lamHU σE J v spl fr (JBar (resV F v) N a t fixLast fc) (lamBar (resV F v) N a t fixLast fc ψ0 χ Sd nb) := by sorry
