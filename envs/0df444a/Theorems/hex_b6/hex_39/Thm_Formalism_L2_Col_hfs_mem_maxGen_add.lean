-- Prove2me | Theorems.hex_b6.hex_39.Thm_Formalism_L2_Col_hfs_mem_maxGen_add
-- name    : Formalism.L2.Col.hfs_mem_maxGen_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:09.636494+00:00
-- url     : https://prove2.me/theorems/b6390260-4dc3-51d4-9113-9ec48d2cc2b4
-- title:
--   Col: hfs mem max Gen add
-- statement:
--   The Col construction uses the hfs mem max Gen add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L78-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L78-L98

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
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]

theorem Formalism.L2.Col.hfs_mem_maxGen_add {g h : Module.End L W} (hgh : Commute g h) {a b : L} {v : W}
    (hg : v ∈ g.maxGenEigenspace a) (hh : v ∈ h.maxGenEigenspace b) : v ∈ (g + h).maxGenEigenspace (a + b) := by sorry
