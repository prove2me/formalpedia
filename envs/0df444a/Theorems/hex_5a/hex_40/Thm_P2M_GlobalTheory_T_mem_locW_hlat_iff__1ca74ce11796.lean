-- Prove2me | Theorems.hex_5a.hex_40.Thm_P2M_GlobalTheory_T_mem_locW_hlat_iff__1ca74ce11796
-- name    : P2M_GlobalTheory_T_mem_locW_hlat_iff__1ca74ce11796
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:17.069429+00:00
-- url     : https://prove2.me/theorems/5a400a00-eb84-5f7f-acf7-75144f1fd963
-- title:
--   P2 M Global Theory T mem loc W hlat iff  1ca74ce11796: P2 M Global Theory T mem loc W hlat iff  1ca74ce11796
-- statement:
--   The P2 M Global Theory T mem loc W hlat iff  1ca74ce11796 construction uses the P2 M Global Theory T mem loc W hlat iff  1ca74ce11796 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocWHlatIffStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocWHlatIffStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIff
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIffStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_locW_hlat_iff__1ca74ce11796 : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] (emb : ι → E →+* K) (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K)), (∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ)) → ∀ {n : ℕ} (S : GStep E K n) (lam : ι → DomWeight n) (h : (S.fam emb lam).Ok), S.Ok → ∀ (w : Pl.Pl) (x : (S.hlat emb lam h).V), x ∈ locW Pl w (S.hlat emb lam h).L ↔ ∀ c, x.1 c ∈ locW Pl w (delAtr emb lam (S.Lsh c.1 (S.rep c))) := by sorry

alias «GlobalTheory».«T».«mem_locW_hlat_iff'» := P2M_GlobalTheory_T_mem_locW_hlat_iff__1ca74ce11796
