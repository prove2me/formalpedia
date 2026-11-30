-- Prove2me | Theorems.hex_6e.hex_20.Thm_GlobalTheory_SubReal_cnorm_mulVec_isometry
-- name    : GlobalTheory.SubReal.cnorm_mulVec_isometry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:42:01.04028+00:00
-- url     : https://prove2.me/theorems/6e20a6bb-d952-4a49-b4cb-3778f81d3f8d
-- title:
--   Sub Real: cnorm mul Vec isometry
-- statement:
--   The Sub Real construction uses the cnorm mul Vec isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometricRealisationOfSublattice.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsometricRealisationOfSublattice.lean#L18-L26

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_93.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricRealisationOfSublattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.SubReal

theorem GlobalTheory.SubReal.cnorm_mulVec_isometry {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]
    (P : Matrix m k ℂ) (h : Pᴴ * P = 1) (u : k → ℂ) :
    cnorm (P *ᵥ u) = cnorm u := by sorry
