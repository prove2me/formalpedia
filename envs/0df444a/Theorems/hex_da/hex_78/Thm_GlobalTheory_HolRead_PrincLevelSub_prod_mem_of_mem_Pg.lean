-- Prove2me | Theorems.hex_da.hex_78.Thm_GlobalTheory_HolRead_PrincLevelSub_prod_mem_of_mem_Pg
-- name    : GlobalTheory.HolRead.PrincLevelSub.prod_mem_of_mem_Pg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:53:15.536915+00:00
-- url     : https://prove2.me/theorems/da78e0c7-5570-5f35-8806-9d03ed05900a
-- title:
--   Princ Level Sub: prod mem of mem Pg
-- statement:
--   The Princ Level Sub construction uses the prod mem of mem Pg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterTrivialOnSubgroup.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCharacterTrivialOnSubgroup.lean#L11-L18

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_62.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.PrincLevelSub

theorem GlobalTheory.HolRead.PrincLevelSub.prod_mem_of_mem_Pg {D : D7} {T0 : Type} {L : LevCh D T0} {μ0 : T0} (hL : L.Is μ0) {PP : Pl D.host.E}
    (hP : PP ∈ L.Pg) : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by sorry
