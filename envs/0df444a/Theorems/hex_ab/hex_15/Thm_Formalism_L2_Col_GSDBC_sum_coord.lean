-- Prove2me | Theorems.hex_ab.hex_15.Thm_Formalism_L2_Col_GSDBC_sum_coord
-- name    : Formalism.L2.Col.GSDBC.sum_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:27.612913+00:00
-- url     : https://prove2.me/theorems/ab157dba-4667-559c-a21a-c614bc6215b0
-- title:
--   GSDBC: sum coord
-- statement:
--   The GSDBC construction uses the sum coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L251-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L251-L262

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] (ι : K →+* L)
open Formalism.L2.Col.GSDBC
variable {ι} {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
variable (F : CoefFrame ι)

theorem Formalism.L2.Col.GSDBC.sum_coord (x : S'.V) : ∑ k, F.e k • b.j (b.coord F k x) = x := by sorry
