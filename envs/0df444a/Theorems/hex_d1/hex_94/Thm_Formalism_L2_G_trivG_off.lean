-- Prove2me | Theorems.hex_d1.hex_94.Thm_Formalism_L2_G_trivG_off
-- name    : Formalism.L2.G.trivG_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:40:53.390299+00:00
-- url     : https://prove2.me/theorems/d19446e9-2a66-5961-a419-7f72dd2d88b9
-- title:
--   G: triv G off
-- statement:
--   The G construction uses the triv G off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteCompG.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/FiniteCompG.lean#L36-L41

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E)
  (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F)))

theorem Formalism.L2.G.trivG_off (p : ℕ) (y : UPts σE J (FiniteAdeleRing (𝓞 F) F)) (v : HeightOneSpectrum (𝓞 F))
    (h : ((p : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    bc (prV (E := E) v) (trivG σE J p y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) =
      bc (prV (E := E) v) (y : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) := by sorry
