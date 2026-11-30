-- Prove2me | Theorems.hex_c4.hex_59.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockRepresentationsSemisimple_IsoBlock_rank_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.IsoBlock.rank_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:35.942445+00:00
-- url     : https://prove2.me/theorems/c459e7dd-f545-59e7-8c9e-0d8b1136d843
-- title:
--   Iso Block: rank eq
-- statement:
--   The Iso Block construction uses the rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockComplementLattice.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockComplementLattice.lean#L60-L63

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {O Γ : Type} [CommRing O] [IsDomain O] [Group Γ]

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.IsoBlock.rank_eq {n a t : ℕ} {r : Γ →* GL (Fin n) O} {ρ : Γ →* GL (Fin a) O}
    {χ : ℕ → (Γ →* Oˣ)} (h : IsoBlock r ρ χ t) : n = a + t := by sorry
