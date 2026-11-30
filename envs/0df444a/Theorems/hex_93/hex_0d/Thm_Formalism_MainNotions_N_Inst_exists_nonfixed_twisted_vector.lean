-- Prove2me | Theorems.hex_93.hex_0d.Thm_Formalism_MainNotions_N_Inst_exists_nonfixed_twisted_vector
-- name    : Formalism.MainNotions.N.Inst.exists_nonfixed_twisted_vector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:33:55.046559+00:00
-- url     : https://prove2.me/theorems/930d646e-950a-5dfe-b3c1-ad88259a3afd
-- title:
--   Inst: exists nonfixed twisted vector
-- statement:
--   The Inst construction uses the exists nonfixed twisted vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1049-L1068
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1049-L1068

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
variable {i : N.Loc} {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}

theorem Formalism.MainNotions.N.Inst.exists_nonfixed_twisted_vector
    (hG6 : ∀ x : N.X i, (∃ u : Fin R.nV → KK N i, u ≠ 0 ∧ ∀ g,
      (mapM (toK N i) (rO N i r x) g).mulVec u =
        toK N i ((chiU N i 1 g : (N.O i)ˣ) : N.O i) • u) → x ∈ N.Z i)
    (x : N.X i) (hx : x ∉ N.Z i) (η : Fin R.nV → KK N i) (hη : η ≠ 0) :
    ∃ g : GE N, toK N i (((chiU N i 1 g)⁻¹ : (N.O i)ˣ) : N.O i) •
      (mapM (toK N i) (rO N i r x) g).mulVec η ≠ η := by sorry
