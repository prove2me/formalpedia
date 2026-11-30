-- Prove2me | Theorems.hex_64.hex_d0.Thm_GlobalTheory_CompanionTheory_LeviChain_bd_allT
-- name    : GlobalTheory.CompanionTheory.LeviChain.bd_allT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:50.399256+00:00
-- url     : https://prove2.me/theorems/64d0a343-a81c-5356-ae4d-ea0f3fcac811
-- title:
--   Levi Chain: bd all T
-- statement:
--   The Levi Chain construction uses the bd all T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L86-L95

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}

theorem GlobalTheory.CompanionTheory.LeviChain.bd_allT (E : Fin n → Fin n → Module.End ℂ V) (x : Cn n V) :
    bd (allT n) E x = (∑ i : Pos n, lift n (E i.1.1 i.1.2) (ann i x)) +
      ∑ i : Pos n, ∑ j : Pos n, ∑ k : Pos n,
        if i.1.2 = j.1.1 ∧ k.1.1 = i.1.1 ∧ k.1.2 = j.1.2 then cre k (ann j (ann i x)) else 0 := by sorry
