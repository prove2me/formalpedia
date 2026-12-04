-- Prove2me | Theorems.hex_69.hex_a0.Thm_Formalism_L2_Col_hfs_rhoV
-- name    : Formalism.L2.Col.hfs_rhoV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:10:51.986472+00:00
-- url     : https://prove2.me/theorems/69a0a963-e8dd-5804-8933-49838dee7bc7
-- title:
--   Col: hfs rho V
-- statement:
--   The Col construction uses the hfs rho V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSCoef.lean#L180-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSCoef.lean#L180-L184

import Mathlib
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L) {σ : Type} [Fintype σ] {n : ℕ} (lam : σ → DomWeight n)
variable [NumberField K] [NumberField L] {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.hfs_rhoV (emb : σ → E →+* K) (γ : GL (Fin n) E) (v : VV K lam) :
    rhoV (fun τ => ι.comp (emb τ)) lam γ (hfsJ ι lam v) = hfsJ ι lam (rhoV emb lam γ v) := by sorry
