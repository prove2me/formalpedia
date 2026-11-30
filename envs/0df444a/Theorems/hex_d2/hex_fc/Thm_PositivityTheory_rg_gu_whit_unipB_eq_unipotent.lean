-- Prove2me | Theorems.hex_d2.hex_fc.Thm_PositivityTheory_rg_gu_whit_unipB_eq_unipotent
-- name    : PositivityTheory.rg.gu.whit.unipB_eq_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:12.987623+00:00
-- url     : https://prove2.me/theorems/d2fcb3a1-0248-574f-ba5b-5759789036a7
-- title:
--   whit: unip B eq unipotent
-- statement:
--   The whit construction uses the unip B eq unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/WhittakerCuspidal/UnipBEqUnipotent.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/WhittakerCuspidal/UnipBEqUnipotent.lean#L11-L19

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.rg PositivityTheory.rg.gu PositivityTheory.rg.gu.whit

theorem PositivityTheory.rg.gu.whit.unipB_eq_unipotent (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) : unipB k (Fin n) = GroundTheory.Automorphic.Iwasawa.unipotent k n := by sorry
