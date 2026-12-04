-- Prove2me | Theorems.hex_d0.hex_32.Thm_UpperTheory_ConvolutionTheory_Loc_whitOne
-- name    : UpperTheory.ConvolutionTheory.Loc.whitOne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:26:12.157117+00:00
-- url     : https://prove2.me/theorems/d0321da3-40e8-57cb-86c3-d83acc36e20a
-- title:
--   Loc: whit One
-- statement:
--   The Loc construction uses the whit One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/WhitOne.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/WhitOne.lean#L6-L10

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_ed.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_WhitOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.whitOne :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V), IsSmooth π → π.IsIrreducible → ∀ ψ : AddChar E Circle, Continuous ψ → ψ ≠ 1 →
      Module.rank ℂ (TwJacquet π (unipB E (Fin n)) (GlobalTheory.LocGL.whitChar ψ n)) ≤ 1 := by sorry
