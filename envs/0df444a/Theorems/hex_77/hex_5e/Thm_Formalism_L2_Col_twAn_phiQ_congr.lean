-- Prove2me | Theorems.hex_77.hex_5e.Thm_Formalism_L2_Col_twAn_phiQ_congr
-- name    : Formalism.L2.Col.twAn_phiQ_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:23:43.092413+00:00
-- url     : https://prove2.me/theorems/775e9d79-c571-5a5b-bf30-61a4f7c621d8
-- title:
--   Col: tw An phi Q congr
-- statement:
--   The Col construction uses the tw An phi Q congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L81-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L81-L125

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

theorem Formalism.L2.Col.twAn_phiQ_congr (q : ℕ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0)
    {k₀ r c' n' c n : ℕ} (x x' : HomE E (n' + c') (n + c)) (hrn : r ≤ n + c) (hrn' : r ≤ n' + c')
    (hD : ∀ p p', p < n + c → p' < n' + c' → ∃ d, IntAt P d ∧
      LocE.entB q k₀ c' n' c n 0 0 x' p p' = LocE.entB q k₀ c' n' c n 0 0 x p p' + q * d) :
    LocE.PhiQ (P := P) q ξ k₀ r c' n' c n x' = LocE.PhiQ (P := P) q ξ k₀ r c' n' c n x := by sorry
