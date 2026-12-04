-- Prove2me | Theorems.hex_61.hex_40.Thm_GlobalTheory_HeckeLocN_trPsi_pr
-- name    : GlobalTheory.HeckeLocN.trPsi_pr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:29:21.793751+00:00
-- url     : https://prove2.me/theorems/6140c4b5-bd3f-5766-9319-5d4542758fc0
-- title:
--   Hecke Loc N: tr Psi pr
-- statement:
--   The Hecke Loc N construction uses the tr Psi pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptySpec.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptySpec.lean#L38-L43

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_20.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptySpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocN
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂} {i : LocT B} {j : ℕ} {w : what₂.places.Pl}
  (h : jOf B i = j ∧ wOf B i = w)
variable (hC : PartCompl B) (hL : MtLoc B hC)

theorem GlobalTheory.HeckeLocN.trPsi_pr (x : what₂.MtL (what₂.muTw (wOf B i)) (jOf B i)) (x' : what₂.MtL (what₂.muTw w) j) (hx : HEq x' x) :
    trPsi h hC hL (prMtC B hC hL i x) - B.iV j w x' ∈ NCov.off (heckeAlg0 B j w) (mxC B j w i) := by sorry
