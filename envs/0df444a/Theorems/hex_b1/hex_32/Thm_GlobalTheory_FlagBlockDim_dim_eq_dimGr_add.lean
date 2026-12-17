-- Prove2me | Theorems.hex_b1.hex_32.Thm_GlobalTheory_FlagBlockDim_dim_eq_dimGr_add
-- name    : GlobalTheory.FlagBlockDim.dim_eq_dimGr_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:17:02.0657+00:00
-- url     : https://prove2.me/theorems/b1323cbd-8b5d-5ccf-a120-af6f7b003028
-- title:
--   Flag Block Dim: dim eq dim Gr add
-- statement:
--   The Flag Block Dim construction uses the dim eq dim Gr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimEqDimGrAdd.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimEqDimGrAdd.lean#L31-L36

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CovTest GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagBlockDim

theorem GlobalTheory.FlagBlockDim.dim_eq_dimGr_add {D : Formalism.BasicNotions.D7} (O : GlobalTheory.Mean4O.Setup D) (c : O.s.Comp) :
    dimGr D.what₂.Tau O.N O.j +
        ∑ a : D.what₂.Tau × Bool, rkB D.what₂.Tau O.N O.j a * (rkB D.what₂.Tau O.N O.j a - 1) / 2 =
      (O.var c).dim := by sorry
