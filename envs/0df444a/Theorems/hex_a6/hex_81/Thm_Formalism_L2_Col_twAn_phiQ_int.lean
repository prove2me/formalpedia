-- Prove2me | Theorems.hex_a6.hex_81.Thm_Formalism_L2_Col_twAn_phiQ_int
-- name    : Formalism.L2.Col.twAn_phiQ_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:16:27.857925+00:00
-- url     : https://prove2.me/theorems/a681fc3b-9af0-5392-ad29-af11124e9a1f
-- title:
--   Col: tw An phi Q int
-- statement:
--   The Col construction uses the tw An phi Q int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L44-L59

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_phiQ_int (q : ℕ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r c' n' c n : ℕ} (hk' : k₀ ≤ n') (hk : k₀ ≤ n)
    (x : HomE E (n' + c') (n + c)) (h : LocE.PhiQ (P := P) q ξ k₀ r c' n' c n x ≠ 0) (s : Fin (n' + c')) (l : Fin (n + c)) :
    IntAt P (x (Pi.single s 1) l) := by sorry
