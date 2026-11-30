-- Prove2me | Theorems.hex_9b.hex_78.Thm_UpperTheory_N_TBLoc_ses
-- name    : UpperTheory.N.TBLoc.ses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:01:50.713654+00:00
-- url     : https://prove2.me/theorems/9b78a576-148a-456c-8777-44daf8c91b3f
-- title:
--   TBLoc: ses
-- statement:
--   The TBLoc construction uses the ses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LenLeTorsion.lean#L153-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LenLeTorsion.lean#L153-L172

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_e5.hex_93.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenLeTorsion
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.TBLoc
open Formalism.MainNotions.LocalSituation
variable (S : Sit) [IsTopologicalRing S.LL] [IsDomain S.O] [IsPrincipalIdealRing S.O]
  (Yt : LocLat S.G S.Qp S.LL S.O) (p : Yt.V →ₗ[S.LL] S.LL) (e₀ : Yt.V) (hpe : p e₀ = 1)
  (hp : ∀ g v, p (Yt.ρ g v) = p v) (hint : ∀ v ∈ Yt.L.T, p v ∈ Set.range (algebraMap S.O S.LL))
  (he₀ : e₀ ∈ Yt.L.T) (hinj : Function.Injective (algebraMap S.O S.LL))

theorem UpperTheory.N.TBLoc.ses : IsSESLat (Qp := S.Qp) (incHom S Yt p e₀ hpe hp hint he₀) (projHom S Yt p hp hint hinj) := by sorry
