-- Prove2me | Theorems.hex_b5.hex_f5.Thm_UpperTheory_V_KH_tupExact
-- name    : UpperTheory.V.KH.tupExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:38.494421+00:00
-- url     : https://prove2.me/theorems/b5f53227-c247-41fc-a6fd-6c6f0cf54692
-- title:
--   KH: tup Exact
-- statement:
--   The KH construction uses the tup Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TupExact.lean#L58-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/TupExact.lean#L58-L90

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_45.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_AltDoubleSum
import Definitions.hex_56.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_BdMem
import Definitions.hex_7e.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TupExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.tupExact :
    ∀ (I : Type) (S : ∀ n, Set (Fin n → I)) (hF : UpperTheory.V.ConeExtensionAcyclic.FaceClosed S), (S 0).Nonempty →
      UpperTheory.V.ConeExtensionAcyclic.Acyc S → ∀ m : ℕ,
      FaceExactTo (fun p => S (p + 1))
        (fun p i t => ⟨t.1 ∘ i.succAbove, hF (p + 1) t.1 t.2 i⟩) m := by sorry
