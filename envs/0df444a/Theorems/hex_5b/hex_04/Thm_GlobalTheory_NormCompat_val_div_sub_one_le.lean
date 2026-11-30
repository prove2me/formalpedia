-- Prove2me | Theorems.hex_5b.hex_04.Thm_GlobalTheory_NormCompat_val_div_sub_one_le
-- name    : GlobalTheory.NormCompat.val_div_sub_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:05:20.282693+00:00
-- url     : https://prove2.me/theorems/5b04d2a1-b7aa-5257-ad6b-6b8053070c4e
-- title:
--   Norm Compat: val div sub one le
-- statement:
--   The Norm Compat construction uses the val div sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArtinRestrictEqArtinNormSinglePlace.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArtinRestrictEqArtinNormSinglePlace.lean#L21-L29

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_10.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsoluteGaloisAbelianizationEqOneOfMemOpenSubgroStatement
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictScalarsHomContinuousKrullStatement
import Definitions.hex_c8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdIdeleCharGlobalUnitEqOneStatement
import Definitions.hex_65.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIdeleSubgroupContainsCongruenceUnitsStatement
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormCloseToOneOfCloseAbovePlaceStatement
import Definitions.hex_b9.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterGlobalArtinUnitsTrivialUniformiserPowerStatement
import Definitions.hex_68.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdLocalValuesGlobalOverPlacesAboveStatement
import Definitions.hex_4e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApproxFinitePlacesNumberFieldTargetStatement
import Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetPlacesOverFinsetPlacesStatement
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTotallyComplexOfAlgebraOfIsTotallyComplexStatement
import Definitions.hex_16.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArtinRestrictEqArtinNormSinglePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
open GlobalTheory GlobalTheory.NormCompat

theorem GlobalTheory.NormCompat.val_div_sub_one_le {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {a c : K}
    (hc : c ≠ 0) {N m : ℕ} (hm : (WithZero.log (w.valuation K c)).natAbs ≤ m)
    (h : w.valuation K (a - c) ≤ WithZero.exp (-((N : ℤ) + m))) :
    w.valuation K (a / c - 1) ≤ WithZero.exp (-(N : ℤ)) := by sorry
