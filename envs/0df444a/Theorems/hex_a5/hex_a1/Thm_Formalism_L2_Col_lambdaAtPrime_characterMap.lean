-- Prove2me | Theorems.hex_a5.hex_a1.Thm_Formalism_L2_Col_lambdaAtPrime_characterMap
-- name    : Formalism.L2.Col.lambdaAtPrime_characterMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:16:00.268619+00:00
-- url     : https://prove2.me/theorems/a5a135dd-eecf-54f9-bce2-812ae1c68813
-- title:
--   Col: lambda At Prime character Map
-- statement:
--   The Col construction uses the lambda At Prime character Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L216-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSData.lean#L216-L220

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L) {κ : Type} [CommRing κ] {n : ℕ}

theorem Formalism.L2.Col.lambdaAtPrime_characterMap {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ξ : Chr F E K)
    (ht : ∀ v : HeightOneSpectrum (𝓞 F), wildAt E v ≤ ξ.ker) (P : HeightOneSpectrum (𝓞 E)) (n a b : ℕ) :
    lamQP (chrMap ι ξ) P n a b = (Units.map ι.toMonoidHom).comp (lamQP ξ P n a b) := by sorry
