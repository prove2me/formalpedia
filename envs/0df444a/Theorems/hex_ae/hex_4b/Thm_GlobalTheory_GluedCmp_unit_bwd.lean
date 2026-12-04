-- Prove2me | Theorems.hex_ae.hex_4b.Thm_GlobalTheory_GluedCmp_unit_bwd
-- name    : GlobalTheory.GluedCmp.unit_bwd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:37:27.755387+00:00
-- url     : https://prove2.me/theorems/ae4b9f0f-7d8e-5db7-89c6-05fef9e3a37c
-- title:
--   Glued Cmp: unit bwd
-- statement:
--   The Glued Cmp construction uses the unit bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedLatticePrescribedLocalComponents.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluedLatticePrescribedLocalComponents.lean#L30-L37

import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_49.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticePrescribedLocalComponents
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.GluedCmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {A : Type} [CommRing A] {n k : ℕ} (m : Matrix (Fin n) (Fin k) A) (z : Fin n → A) {e t T : A}

theorem GlobalTheory.GluedCmp.unit_bwd (he : e * e = e) (ht : t * T = 1) (x f : Fin k → A) (hx : e • x = x) (a : A) :
    m *ᵥ x + (a * e) • z = m *ᵥ ((x - (a * e) • T • f) + (a * e * T) • f) + (a * e * T * t) • z ∧
      e • (m *ᵥ x + (a * e) • z) = m *ᵥ x + (a * e) • z := by sorry
