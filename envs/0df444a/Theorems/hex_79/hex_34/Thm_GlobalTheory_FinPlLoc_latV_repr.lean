-- Prove2me | Theorems.hex_79.hex_34.Thm_GlobalTheory_FinPlLoc_latV_repr
-- name    : GlobalTheory.FinPlLoc.latV_repr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:01:27.945482+00:00
-- url     : https://prove2.me/theorems/7934fa01-5b7e-527a-8a0f-6d56f9512e8d
-- title:
--   Fin Pl Loc: lat V repr
-- statement:
--   The Fin Pl Loc construction uses the lat V repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L354-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicPointComponentsAtPlacesLatticesVacua.lean#L354-L387

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}

theorem GlobalTheory.FinPlLoc.latV_repr {S : HSp D} {L : Lat S} {Q : Pl D → Prop} {t : ℕ} (g : Fin t → Fin S.rank → D.host.E)
    (hgen : ∀ x ∈ L, ∃ c : Fin t → ℤ, x = ∑ k, c k • g k) {z : Fin S.rank → AE D} (hz : z ∈ latV S L Q) :
    ∃ β : Fin t → Af D.host.F, (∀ k, β k ∈ intAf D.host.F ∧ ∀ w, ¬ Q w → evalV D.host.F w (β k) = 0) ∧
      z = fun i => ∑ k, pairA D.host.F 0 (β k) ⊗ₜ[D.host.F] g k i := by sorry
