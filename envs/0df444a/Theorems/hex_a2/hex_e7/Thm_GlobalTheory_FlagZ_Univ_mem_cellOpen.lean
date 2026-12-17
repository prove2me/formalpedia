-- Prove2me | Theorems.hex_a2.hex_e7.Thm_GlobalTheory_FlagZ_Univ_mem_cellOpen
-- name    : GlobalTheory.FlagZ.Univ.mem_cellOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:42:22.28972+00:00
-- url     : https://prove2.me/theorems/a2e72c71-b260-59b0-9b14-5016a5302be0
-- title:
--   Univ: mem cell Open
-- statement:
--   The Univ construction uses the mem cell Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionCellFl.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionCellFl.lean#L31-L33

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
variable (ι : Type) [Fintype ι] (N : ℕ)

theorem GlobalTheory.FlagZ.Univ.mem_cellOpen {w : ι → Equiv.Perm (Fin N)} {y : Fl ι N} :
    y ∈ cellOpen ι N w ↔ y ∈ Set.range (cell Prod.fst Prod.snd w) := by sorry
