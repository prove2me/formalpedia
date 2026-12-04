-- Prove2me | Theorems.hex_a1.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_pull_coords
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.pull_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:56:18.109275+00:00
-- url     : https://prove2.me/theorems/a1df87b8-99c9-56e1-977c-9638280b6fb1
-- title:
--   Trace Integrality: pull coords
-- statement:
--   The Trace Integrality construction uses the pull coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L83-L96

import Mathlib
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.Herm Formalism.L2.Geo.Def.G1
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [IsTotallyComplex E]
  [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.pull_coords (Q : HLat K) (hQ : Q.Good) {n : ℕ} (f : (Fin n → K) →ₗ[K] Q.V) (hinj : Function.Injective f)
    (hsurj : Function.Surjective f) :
    ∃ XK : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ, (∀ v, IsUnit (XK v).det) ∧
      (∀ v z, normAt (Pi.basisFun K (Fin n)) XK v z = normAt Q.b Q.X v (f z)) ∧
      (Q.L.comap (f.restrictScalars (𝓞 K))).FG ∧
      Q.mu = muDef (Pi.basisFun K (Fin n)) XK (Q.L.comap (f.restrictScalars (𝓞 K))) := by sorry
