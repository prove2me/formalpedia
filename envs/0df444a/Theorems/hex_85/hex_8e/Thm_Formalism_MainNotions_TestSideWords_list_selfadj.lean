-- Prove2me | Theorems.hex_85.hex_8e.Thm_Formalism_MainNotions_TestSideWords_list_selfadj
-- name    : Formalism.MainNotions.TestSideWords.list_selfadj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:58:19.153895+00:00
-- url     : https://prove2.me/theorems/858e2bbc-5cc9-57b8-94f9-6735a771dec0
-- title:
--   Test Side Words: list selfadj
-- statement:
--   The Test Side Words construction uses the list selfadj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/CommPresIsoSub.lean#L180-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/CommPresIsoSub.lean#L180-L192

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
variable {E ee}

theorem Formalism.MainNotions.TestSideWords.list_selfadj (B : V → V → K) (l : List (Module.End K V)) (hc : ∀ x ∈ l, ∀ y ∈ l, x * y = y * x)
    (hB : ∀ a ∈ l, ∀ F G, B (a F) G = B F (a G)) : ∀ F G, B (l.prod F) G = B F (l.prod G) := by sorry
