-- Prove2me | Theorems.hex_da.hex_59.Thm_UpperTheory_ConvolutionTheory_Loc_rigidNear
-- name    : UpperTheory.ConvolutionTheory.Loc.rigidNear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:44:57.86649+00:00
-- url     : https://prove2.me/theorems/da59b6d0-48de-5216-8c1f-c9cebea5971d
-- title:
--   Loc: rigid Near
-- statement:
--   The Loc construction uses the rigid Near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/RigidNear.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/RigidNear.lean#L13-L20

import Definitions.hex_f6.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_01.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SgIterateEqSelf
import Definitions.hex_6c.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RigidNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.rigidNear :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ r : ValueGroupWithZero E, r < valuation E (q : E) →
      ∀ u ∈ ball n r, ∀ u' ∈ ball n r, sg σ u = u → sg σ u' = u' → ∀ g : GL (Fin n) E, g⁻¹ * u * sg σ g = u' → sg σ g = g := by sorry
