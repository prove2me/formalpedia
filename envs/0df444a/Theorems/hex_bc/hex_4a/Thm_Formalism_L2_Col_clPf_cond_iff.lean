-- Prove2me | Theorems.hex_bc.hex_4a.Thm_Formalism_L2_Col_clPf_cond_iff
-- name    : Formalism.L2.Col.clPf_cond_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:28:51.964211+00:00
-- url     : https://prove2.me/theorems/bc4a1f9a-23f4-5f16-8312-65e50625cbc7
-- title:
--   Col: cl Pf cond iff
-- statement:
--   The Col construction uses the cl Pf cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L171-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L171-L232

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.clPf_cond_iff (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t j c n : ℕ}
    (hr : k₀ + rS < r) (han : r + (j - 1) * t ≤ n + c) (M : ℕ → ℕ → E) :
    symPhiCond P q k₀ rS r t j c n M ↔
      (∀ p p', p < n + c → p' < r + (j - 1) * t → IntAt P (M p p')) ∧
        clPfPat k₀ rS r t (n + c) (r + (j - 1) * t) (fun p p' => redP P (M p p')) := by sorry
