-- Prove2me | Theorems.hex_55.hex_50.Thm_GlobalTheory_CycRing_sb_sb
-- name    : GlobalTheory.CycRing.sb_sb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:36:27.618467+00:00
-- url     : https://prove2.me/theorems/555008d8-7c0e-4397-8ba8-2e4e0c511ea4
-- title:
--   Cyc Ring: sb sb
-- statement:
--   The Cyc Ring construction uses the sb sb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomic.lean#L78-L82

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k]

theorem GlobalTheory.CycRing.sb_sb {f g f' g' : k⟦X⟧} {hf : X ∣ f} {hg : X ∣ g} {hf' : X ∣ f'} {hg' : X ∣ g'}
    (h : sb g hg f = sb g' hg' f') (a : k⟦X⟧) : sb g hg (sb f hf a) = sb g' hg' (sb f' hf' a) := by sorry
