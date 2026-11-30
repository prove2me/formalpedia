-- Prove2me | Theorems.hex_95.hex_25.Thm_UpperTheory_V_Kum_cardSel
-- name    : UpperTheory.V.Kum.cardSel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:14.115333+00:00
-- url     : https://prove2.me/theorems/95251437-6425-447d-81cd-ff960584168f
-- title:
--   Kum: card Sel
-- statement:
--   The Kum construction uses the card Sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/CardSel.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/KummerTheory/CardSel.lean#L18-L44

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_15.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_RadClMul
import Definitions.hex_c9.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_RadClSurj
import Definitions.hex_9a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_RadClKer
import Definitions.hex_08.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardSel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum

theorem UpperTheory.V.Kum.cardSel :
    ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ), n ≠ 0 → Nat.card (SelK S n ⧸ (powK K n).subgroupOf (SelK S n)) = Nat.card (S.unit K ⧸ (powK K n).subgroupOf (S.unit K)) * Nat.card {c : ClS S // c ^ n = 1} := by sorry
