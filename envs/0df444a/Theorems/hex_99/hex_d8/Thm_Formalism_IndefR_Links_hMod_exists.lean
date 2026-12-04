-- Prove2me | Theorems.hex_99.hex_d8.Thm_Formalism_IndefR_Links_hMod_exists
-- name    : Formalism.IndefR.Links.hMod_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:18:43.381148+00:00
-- url     : https://prove2.me/theorems/99d878c8-8740-5f91-a41b-dcdf1015fcae
-- title:
--   Links: h Mod exists
-- statement:
--   The Links construction uses the h Mod exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksLemmas.lean#L108-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksLemmas.lean#L108-L122

import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bb.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCore
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_IndefiniteReal_ArithLemmas
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links

theorem Formalism.IndefR.Links.hMod_exists {X : Type} [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ X) [FiniteDimensional ℂ V]
    (ip : X → X → ℂ) (hadd : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ip (x + y) z = ip x z + ip y z)
    (hsm : ∀ (c : ℂ), ∀ x ∈ V, ∀ y ∈ V, ip (c • x) y = star c * ip x y)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, star (ip y x) = ip x y) (hpos : ∀ x ∈ V, 0 ≤ (ip x x).re)
    (hdef : ∀ x ∈ V, ip x x = 0 → x = 0) : ∃ M : HMod X, M.Is V ip := by sorry
