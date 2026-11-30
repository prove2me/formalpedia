-- Prove2me | Theorems.hex_a9.hex_c7.Thm_GlobalTheory_CNorm_exists_uniformizer_lt_one
-- name    : GlobalTheory.CNorm.exists_uniformizer_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:38:05.676776+00:00
-- url     : https://prove2.me/theorems/a9c7070d-b990-457b-b64c-726e28ef975c
-- title:
--   CNorm: exists uniformizer lt one
-- statement:
--   The CNorm construction uses the exists uniformizer lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ValuationUnramifiedKummerOfCoprimeUnit.lean#L42-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ValuationUnramifiedKummerOfCoprimeUnit.lean#L42-L69

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_a2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisPlacesTransitive
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_24.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ValuationUnramifiedKummerOfCoprimeUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.exists_uniformizer_lt_one (E : Type) [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (T : Finset (HeightOneSpectrum (𝓞 E))) (hw : w ∈ T) :
    ∃ y : E, w.valuation E y = WithZero.exp (-1) ∧ ∀ w' ∈ T, w'.valuation E y < 1 := by sorry
