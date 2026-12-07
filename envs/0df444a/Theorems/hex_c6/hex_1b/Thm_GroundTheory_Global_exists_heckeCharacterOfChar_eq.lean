-- Prove2me | Theorems.hex_c6.hex_1b.Thm_GroundTheory_Global_exists_heckeCharacterOfChar_eq
-- name    : GroundTheory.Global.exists_heckeCharacterOfChar_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:23.548991+00:00
-- url     : https://prove2.me/theorems/c61bd231-df16-5887-b2fd-20152c5084c4
-- title:
--   Global: exists hecke Character Of Char eq
-- statement:
--   The Global construction uses the exists hecke Character Of Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimExistence.lean#L33-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDimExistence.lean#L33-L89

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]

theorem GroundTheory.Global.exists_heckeCharacterOfChar_eq (ψ : HeckeCharacter K) (hψ : IsOfFinOrder ψ) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsAbelianGalois K L)
      (χ : Gal(L/K) →* ℂˣ), Function.Injective χ ∧ heckeCharacterOfChar χ = ψ := by sorry
