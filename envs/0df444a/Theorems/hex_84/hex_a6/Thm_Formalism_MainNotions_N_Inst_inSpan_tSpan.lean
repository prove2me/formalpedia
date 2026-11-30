-- Prove2me | Theorems.hex_84.hex_a6.Thm_Formalism_MainNotions_N_Inst_inSpan_tSpan
-- name    : Formalism.MainNotions.N.Inst.inSpan_tSpan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:17:11.291696+00:00
-- url     : https://prove2.me/theorems/84a66ba0-80ec-5a5d-985a-371b692bac68
-- title:
--   Inst: in Span t Span
-- statement:
--   The Inst construction uses the in Span t Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L917-L941
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L917-L941

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG
variable (i : N.Loc) {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i)) (rep : X' → (GE N →* MatN N i))

theorem Formalism.MainNotions.N.Inst.inSpan_tSpan (Kf : Type) [CommRing Kf] [Algebra (N.O i) Kf] {a : X' → MatN N i}
    (ha : InSpan N i T' rep a) :
    (fun x' => (a x').map (algebraMap (N.O i) Kf)) ∈ tSpan T' (repF N i rep Kf) := by sorry
