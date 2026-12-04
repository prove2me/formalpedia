-- Prove2me | Theorems.hex_d3.hex_a2.Thm_GlobalTheory_SplitHecke_HeckeComp_clause_in
-- name    : GlobalTheory.SplitHecke.HeckeComp.clause_in
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:28:23.046676+00:00
-- url     : https://prove2.me/theorems/d3a22aab-fb3c-5dcb-8fa0-70a342c0aa71
-- title:
--   Hecke Comp: clause in
-- statement:
--   The Hecke Comp construction uses the clause in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeElementComponentMemStandardDoubleCoset.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeElementComponentMemStandardDoubleCoset.lean#L121-L125

import Mathlib
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_7b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeElementComponentMemStandardDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitHecke GlobalTheory.SplitHecke.HeckeComp
variable {D : D7}

theorem GlobalTheory.SplitHecke.HeckeComp.clause_in {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {n : ℕ} {e : A} (he : e * e = e)
    (M : Matrix (Fin n) (Fin n) A) (y : Fin n → A) :
    (fun i => φ e * (M.map φ *ᵥ (fun i => φ (e * y i))) i) = fun i => φ (e * (M *ᵥ y) i) := by sorry
