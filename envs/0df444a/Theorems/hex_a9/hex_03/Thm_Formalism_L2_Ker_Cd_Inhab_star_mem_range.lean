-- Prove2me | Theorems.hex_a9.hex_03.Thm_Formalism_L2_Ker_Cd_Inhab_star_mem_range
-- name    : Formalism.L2.Ker.Cd.Inhab.star_mem_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:21:28.777997+00:00
-- url     : https://prove2.me/theorems/a903a7f5-6998-5254-a98a-469b640060a4
-- title:
--   Inhab: star mem range
-- statement:
--   The Inhab construction uses the star mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/StdLat.lean#L26-L32

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.Inhab
open Formalism.BasicNotions NumberField
variable (D : Car)

theorem Formalism.L2.Ker.Cd.Inhab.star_mem_range (x : D.host.E) (h : x ∈ (algebraMap (𝓞 D.host.E) D.host.E).range) :
    (letI := D.host.cmStar; star x) ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by sorry
