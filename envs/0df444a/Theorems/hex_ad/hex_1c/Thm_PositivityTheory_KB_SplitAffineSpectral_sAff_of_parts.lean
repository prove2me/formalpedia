-- Prove2me | Theorems.hex_ad.hex_1c.Thm_PositivityTheory_KB_SplitAffineSpectral_sAff_of_parts
-- name    : PositivityTheory.KB.SplitAffineSpectral.sAff_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:20:40.677731+00:00
-- url     : https://prove2.me/theorems/ad1c7349-5730-5673-be9c-827acfaa8d44
-- title:
--   Split Affine Spectral: s Aff of parts
-- statement:
--   The Split Affine Spectral construction uses the s Aff of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SAffOfParts.lean#L131-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SAffOfParts.lean#L131-L233

import Definitions.hex_1a.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_InclInj
import Definitions.hex_dd.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SAffOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral
open GluingInclusion

theorem PositivityTheory.KB.SplitAffineSpectral.sAff_of_parts (hCh : SChain) (hSep : SSep) (hCore : Core) (hTr : Transfer) (hSpan : Span)
    (hUnit : Unit) (hEig : Eigen) (hEv : EvCob) : SAff := by sorry
