-- Prove2me | Theorems.hex_d1.hex_2d.Thm_Formalism_L2_Col_clPf_entB_compL
-- name    : Formalism.L2.Col.clPf_entB_compL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:08.280245+00:00
-- url     : https://prove2.me/theorems/d12d510d-1910-5f11-a0cd-69d97ffaa7ef
-- title:
--   Col: cl Pf ent B comp L
-- statement:
--   The Col construction uses the cl Pf ent B comp L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L49-L57

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem Formalism.L2.Col.clPf_entB_compL (hq0 : (q : E) ≠ 0) {k₀ n' c' n c : ℕ} (hk : k₀ ≤ n) (hk' : k₀ ≤ n') (g : Sp E (n + c) →ₗ[E] Sp E (n + c))
    (y : HomE E (n' + c') (n + c)) {p p' : ℕ} (hp : p < n + c) (hp' : p' < n' + c') :
    LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (g ∘ₗ y) p p' =
      ∑ u ∈ Finset.range (n + c), LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g p u *
        LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) y u p' := by sorry
