-- Prove2me | Theorems.hex_9f.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_tcAt_basis
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:01:06.746177+00:00
-- url     : https://prove2.me/theorems/9fb108eb-d10c-5648-9a04-8f6479bbe46d
-- title:
--   Trace Integrality: tc At basis
-- statement:
--   The Trace Integrality construction uses the tc At basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlope.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlope.lean#L21-L32

import Mathlib
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u) (hTV : TSpan D.what₂.LL ((D.fm u).lam 0) = VV D.what₂.LL ((D.fm u).lam 0))
open Classical

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_basis (Z : ZBasis ((D.fm u).lam 0)) (v : InfinitePlace D.what₂.LL) (i : Z.J0) (c c'' : (D.mem u).C.cls 0) :
    tcAt CV v c'' ((coE CV hTV).symm (Pi.single c (Z.basis D.what₂.LL i))) =
      if c'' = c then ((rhoK ((D.fm u).lam 0) (invFr CV v c) (Z.basis ℂ i) : VV ℂ ((D.fm u).lam 0)) : Pol ℂ D.what₂.Tau (D.R.N 0))
      else 0 := by sorry
