-- Prove2me | Theorems.hex_8a.hex_9f.Thm_Formalism_MainNotions_N_Inst_span_lemma_of_charpoly_coeffs
-- name    : Formalism.MainNotions.N.Inst.span_lemma_of_charpoly_coeffs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:08:14.326678+00:00
-- url     : https://prove2.me/theorems/8a9f5032-18dc-559b-9b7e-567f77dc6286
-- title:
--   Inst: span lemma of charpoly coeffs
-- statement:
--   The Inst construction uses the span lemma of charpoly coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1030-L1032
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1030-L1032

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc} (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))

theorem Formalism.MainNotions.N.Inst.span_lemma_of_charpoly_coeffs
    (hG1 : ∀ (g : GE N) (k : ℕ), (fun x : N.X i => ((rO N i r x g).charpolyRev).coeff k) ∈ N.T i) :
    CharpolyCoeffsInSubalgebra N i (N.T i) (rO N i r) := by sorry
