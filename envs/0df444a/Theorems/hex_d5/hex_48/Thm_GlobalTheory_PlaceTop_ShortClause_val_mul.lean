-- Prove2me | Theorems.hex_d5.hex_48.Thm_GlobalTheory_PlaceTop_ShortClause_val_mul
-- name    : GlobalTheory.PlaceTop.ShortClause.val_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:35:24.958701+00:00
-- url     : https://prove2.me/theorems/d548ed55-4954-5a95-9019-bf3647cd6676
-- title:
--   Short Clause: val mul
-- statement:
--   The Short Clause construction uses the val mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledShortLatticeLeOfShortGeneratorBound.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledShortLatticeLeOfShortGeneratorBound.lean#L15-L19

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RamifiedPrimeLossLeValuationPrimePowerStatement
import Definitions.hex_df.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ThcAssembly
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.PlaceTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.PlaceTop.ShortClause

theorem GlobalTheory.PlaceTop.ShortClause.val_mul {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    vLa la (a * b) = vLa la a + vLa la b := by sorry
