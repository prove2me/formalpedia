-- Prove2me | Theorems.hex_8a.hex_14.Thm_Formalism_L2_SG_Pf_saturated_term_classes
-- name    : Formalism.L2.SG.Pf.saturated_term_classes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:47:55.293258+00:00
-- url     : https://prove2.me/theorems/8a1467e7-af02-5ab0-bce5-f2821a1ecdcd
-- title:
--   Pf: saturated term classes
-- statement:
--   The Pf construction uses the saturated term classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1266-L1279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1266-L1279

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.saturated_term_classes {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (hrows : IsRowReps D F0 what₂) (hTF : TermFun D u u')
    (p : HeightOneSpectrum (𝓞 D.host.F)) :
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.G = 0} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.G ≠ 0} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.generic} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.generic} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.relevant} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.relevant} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | t.FeqF} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ t.FeqF} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | termBBne t p} ∧
    TSat (what₂ := what₂) {t : Term D u u' F0 what₂ | ¬ termBBne t p} := by sorry
