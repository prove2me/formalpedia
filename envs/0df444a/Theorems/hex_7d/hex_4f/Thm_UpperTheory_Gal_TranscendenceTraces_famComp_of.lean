-- Prove2me | Theorems.hex_7d.hex_4f.Thm_UpperTheory_Gal_TranscendenceTraces_famComp_of
-- name    : UpperTheory.Gal.TranscendenceTraces.famComp_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:36:58.44544+00:00
-- url     : https://prove2.me/theorems/7d4f6bcd-731f-5ca3-8588-0b4a03c9622e
-- title:
--   Transcendence Traces: fam Comp of
-- statement:
--   The Transcendence Traces construction uses the fam Comp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PFamComp.lean#L65-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PFamComp.lean#L65-L106

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_ae.hex_02.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PFamComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
noncomputable section
open UpperTheory.Gal.TranscendenceTraces.FamilyComposition

theorem UpperTheory.Gal.TranscendenceTraces.famComp_of :
    SumComp → FibFin → FamComp := by sorry
