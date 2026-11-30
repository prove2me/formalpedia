-- Prove2me | Theorems.hex_82.hex_2e.Thm_UpperTheory_V_KH_mainFace
-- name    : UpperTheory.V.KH.mainFace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:19.102571+00:00
-- url     : https://prove2.me/theorems/822e2dc0-ddca-4763-9b08-e14434673f6b
-- title:
--   KH: main Face
-- statement:
--   The KH construction uses the main Face property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/LogLeExp.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/LogLeExp.lean#L59-L66

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_1b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Imports
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH

theorem UpperTheory.V.KH.mainFace (G : Type) [Group G] (X : ℕ → Type) [∀ p, MulAction G (X p)]
    (face : ∀ p, Fin (p + 2) → X (p + 1) → X p)
    (h : ∀ p i (g : G) (x : X (p + 1)), face p i (g • x) = g • face p i x)
    (m A s : ℕ) (hs : 1 ≤ s) (hx : FaceExactTo X face m)
    (ho : ∀ p, p ≤ m → OrbLe G (X p) A) (hst : ∀ p, p ≤ m → StabLe G (X p) s) :
    TorsLe (HZ G m) (bound m A s (m + 2)) := by sorry
