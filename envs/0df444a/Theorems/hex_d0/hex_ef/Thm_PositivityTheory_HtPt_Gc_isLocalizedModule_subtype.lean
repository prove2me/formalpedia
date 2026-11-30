-- Prove2me | Theorems.hex_d0.hex_ef.Thm_PositivityTheory_HtPt_Gc_isLocalizedModule_subtype
-- name    : PositivityTheory.HtPt.Gc.isLocalizedModule_subtype
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:43:40.596156+00:00
-- url     : https://prove2.me/theorems/d0ef92ea-e321-5954-9c33-a49a679b246a
-- title:
--   Gc: is Localized Module subtype
-- statement:
--   The Gc construction uses the is Localized Module subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcBase.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcBase.lean#L8-L50

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc

theorem PositivityTheory.HtPt.Gc.isLocalizedModule_subtype {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω]
    [IsScalarTower A K Ω] (M : Submodule A Ω) (hM : Submodule.span K (M : Set Ω) = ⊤) :
    IsLocalizedModule (nonZeroDivisors A) M.subtype := by sorry
