-- Prove2me | Theorems.hex_85.hex_25.Thm_GlobalTheory_FitHecke_qPl_sub
-- name    : GlobalTheory.FitHecke.qPl_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:50.533599+00:00
-- url     : https://prove2.me/theorems/8525bff5-c4b0-5fb2-ae95-a04125beb742
-- title:
--   Fit Hecke: q Pl sub
-- statement:
--   The Fit Hecke construction uses the q Pl sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L274-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L274-L290

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
open Formalism.L2.Host

theorem GlobalTheory.FitHecke.qPl_sub {D : D7} {cf : CharFrame D} {C : NChoice D} (tp : TupTied D cf C) (w : D.what₂.places.Pl)
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) (j : Fin D.R.m) :
    qPl D (tp.tup (D.what₂.muTw w) j) ⊆ {v | ∃ w' : PlE D.host, NG.OverPl w' v ∧ (w' ∈ C.Q w ∨
      w' ∈ placesOver D.host.E (if D.what₂.places.resChar w = D.host.pde then D.host.pde' else D.host.pde))} := by sorry
