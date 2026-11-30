-- Prove2me | Theorems.hex_95.hex_29.Thm_GlobalTheory_GeoActCompare_TameAB_cFin_tmul
-- name    : GlobalTheory.GeoActCompare.TameAB.cFin_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:26:02.27069+00:00
-- url     : https://prove2.me/theorems/9529f98e-0a97-5be8-80e1-289c438b1c27
-- title:
--   Tame AB: c Fin tmul
-- statement:
--   The Tame AB construction uses the c Fin tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameProductCharacterInverse.lean#L19-L20

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameAB
variable {D : D7}

theorem GlobalTheory.GeoActCompare.TameAB.cFin_tmul (a : Af D.host.F) (e : D.host.E) :
    cFin D (a ⊗ₜ e) = a ⊗ₜ IsCMField.complexConj D.host.E e := by sorry
