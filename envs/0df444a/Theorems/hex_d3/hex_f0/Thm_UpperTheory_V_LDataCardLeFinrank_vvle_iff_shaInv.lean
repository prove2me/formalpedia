-- Prove2me | Theorems.hex_d3.hex_f0.Thm_UpperTheory_V_LDataCardLeFinrank_vvle_iff_shaInv
-- name    : UpperTheory.V.LDataCardLeFinrank.vvle_iff_shaInv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:01:22.388828+00:00
-- url     : https://prove2.me/theorems/d3f06661-bfe5-58ed-af67-43346b3fc22b
-- title:
--   LData Card Le Finrank: vvle iff sha Inv
-- statement:
--   The LData Card Le Finrank construction uses the vvle iff sha Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/ShaLenEqShaInv.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/GaloisCohomologyLength/ShaLenEqShaInv.lean#L75-L85

import Mathlib
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
import Definitions.hex_14.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_NonemptyH0GlobalEquivGaloisImage
import Definitions.hex_4d.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_InfUnram
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaInfl
import Definitions.hex_de.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_VLenIndep
import Definitions.hex_98.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ImageConj
import Definitions.hex_2c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_GalTransport
import Definitions.hex_fb.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_PlaceTransport
import Definitions.hex_4b.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaAbsRes
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.LDataCardLeFinrank

theorem UpperTheory.V.LDataCardLeFinrank.vvle_iff_shaInv (E : Type) [Field E] [NumberField E] (t : ℕ) (B : ℝ) :
    UpperTheory.Top.VVle E t B ↔
      (∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 0 < e → e < t → shaInv E p (e : ℤ) ≠ ⊤) ∧
      ∀ S : Finset Nat.Primes, ∑ l ∈ S, Real.log (l : ℕ) *
        ∑ e ∈ Finset.Ico 1 t, ((@shaInv E _ _ l ⟨l.2⟩ (e : ℤ)).toNat : ℝ) ≤ B := by sorry
