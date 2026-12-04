-- Prove2me | Theorems.hex_d9.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_normE
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.normE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:55:41.774557+00:00
-- url     : https://prove2.me/theorems/d9f5147f-7504-5c33-9959-3c143264f395
-- title:
--   Trace Integrality: norm E
-- statement:
--   The Trace Integrality construction uses the norm E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L71-L81

import Mathlib
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.normE (hc : CMData F E) (S : HSpace E) (X : InfinitePlace E → Matrix (Fin S.rank) (Fin S.rank) ℂ) (v : InfinitePlace E)
    (hX : ((X v)⁻¹).conjTranspose * (X v)⁻¹ = S.gram.map v.embedding) (y : S.V) :
    normAt (Pi.basisFun E (Fin S.rank)) X v (crd S y) = Real.sqrt ((v.embedding (S.hT y y)).re) := by sorry
