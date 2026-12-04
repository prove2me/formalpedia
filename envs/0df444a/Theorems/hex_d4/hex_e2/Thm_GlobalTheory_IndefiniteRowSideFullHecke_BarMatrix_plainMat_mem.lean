-- Prove2me | Theorems.hex_d4.hex_e2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarMatrix_plainMat_mem
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.plainMat_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:45.159714+00:00
-- url     : https://prove2.me/theorems/d4e23402-54cf-5943-b555-fa0e08679660
-- title:
--   Bar Matrix: plain Mat mem
-- statement:
--   The Bar Matrix construction uses the plain Mat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/BarMatrix.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/BarMatrix.lean#L76-L80

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.plainMat_mem {p q n : ℕ} {ε : Fin n → Bool} {e : Ix p q ≃ Fin n} (h : SignCompat ε e) {g : Mat p q}
    (hg : gᴴ * Formalism.UG.Jpq p q * g = Formalism.UG.Jpq p q) : plainMat e g ∈ Formalism.MainNotions.S.UJset ε := by sorry
