-- Prove2me | Theorems.hex_7f.hex_f5.Thm_LateralTheory_E_LeafGlueDimPf_dim_Sp
-- name    : LateralTheory.E.LeafGlueDimPf.dim_Sp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:37:27.641684+00:00
-- url     : https://prove2.me/theorems/7ff5e6e5-6cc1-4bd5-a65e-6c3b36ee7dca
-- title:
--   Leaf Glue Dim Pf: dim Sp
-- statement:
--   The Leaf Glue Dim Pf construction uses the dim Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueDimPf.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueDimPf.lean#L38-L40

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_0d.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueDimPf

theorem LateralTheory.E.LeafGlueDimPf.dim_Sp {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (A : Subalgebra Ω L) :
    topologicalKrullDim (Sp A) = ringKrullDim A := by sorry
