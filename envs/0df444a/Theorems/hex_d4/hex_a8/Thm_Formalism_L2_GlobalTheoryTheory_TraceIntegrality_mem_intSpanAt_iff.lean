-- Prove2me | Theorems.hex_d4.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_intSpanAt_iff
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_intSpanAt_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:58:32.962052+00:00
-- url     : https://prove2.me/theorems/d4a87d22-42a4-5208-90c9-e16c53882dd1
-- title:
--   Trace Integrality: mem int Span At iff
-- statement:
--   The Trace Integrality construction uses the mem int Span At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColLoc.lean#L107-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColLoc.lean#L107-L167

import Mathlib
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_27.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PTenFrames
import Definitions.hex_db.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
attribute [instance] ZBasis.fin ZBasis.dec
variable (D : D7)
variable {D}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_intSpanAt_iff {n : ℕ} (w : D.what₂.places.Pl) (lam : D.what₂.Tau → DomWeight n) (Z : ZBasis lam)
    (y : MvPolynomial (D.what₂.Tau × Fin n × Fin n) D.what₂.LL) :
    y ∈ IntSpanAt D w lam ↔ y ∈ Submodule.span (intW D.what₂.places w)
      (Set.range fun i => MvPolynomial.map (Int.castRingHom D.what₂.LL) (Z.bZ i)) := by sorry
