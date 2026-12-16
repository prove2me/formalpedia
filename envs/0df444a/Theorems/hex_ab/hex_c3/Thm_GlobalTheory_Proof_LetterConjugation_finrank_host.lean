-- Prove2me | Theorems.hex_ab.hex_c3.Thm_GlobalTheory_Proof_LetterConjugation_finrank_host
-- name    : GlobalTheory.Proof.LetterConjugation.finrank_host
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:47:58.536548+00:00
-- url     : https://prove2.me/theorems/abc39bc9-4952-5f25-a610-b908d49f9105
-- title:
--   Letter Conjugation: finrank host
-- statement:
--   The Letter Conjugation construction uses the finrank host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LetterConjugation.lean#L76-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LetterConjugation.lean#L76-L76

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Theorems.hex_cf.hex_91.Thm_GlobalTheory_PinNum_finrank_host

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LetterConjugation

theorem GlobalTheory.Proof.LetterConjugation.finrank_host (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry
