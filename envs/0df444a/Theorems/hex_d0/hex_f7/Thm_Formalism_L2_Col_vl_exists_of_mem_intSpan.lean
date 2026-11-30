-- Prove2me | Theorems.hex_d0.hex_f7.Thm_Formalism_L2_Col_vl_exists_of_mem_intSpan
-- name    : Formalism.L2.Col.vl_exists_of_mem_intSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:33:01.841936+00:00
-- url     : https://prove2.me/theorems/d0f7e872-710b-494e-9575-2b7455d4327c
-- title:
--   Col: vl exists of mem int Span
-- statement:
--   The Col construction uses the vl exists of mem int Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValLatG.lean#L160-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValLatG.lean#L160-L192

import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {ι : Type} [Fintype ι] {n : ℕ} (s : K →+* ℂ)
include hval

theorem Formalism.L2.Col.vl_exists_of_mem_intSpan (w : Pl.Pl) (lam lam' : ι → DomWeight n) (hn : ∀ τ, (lam τ).natW = (lam' τ).natW)
    {P : MvPolynomial (ι × Fin n × Fin n) ℂ} (hP : P ∈ vlIntSpan s Pl w lam') :
    ∃ G ∈ localization₂ (pw w).asIdeal (delStd K lam), MvPolynomial.map s G = P := by sorry
