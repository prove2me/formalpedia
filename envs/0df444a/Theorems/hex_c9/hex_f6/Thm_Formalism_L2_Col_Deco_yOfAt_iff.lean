-- Prove2me | Theorems.hex_c9.hex_f6.Thm_Formalism_L2_Col_Deco_yOfAt_iff
-- name    : Formalism.L2.Col.Deco.yOfAt_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:29:26.337547+00:00
-- url     : https://prove2.me/theorems/c9f61b38-f544-51b6-a7ad-d7de3f8353b4
-- title:
--   Deco: y Of At iff
-- statement:
--   The Deco construction uses the y Of At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L18-L34

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.yOfAt_iff {d : Deco E n ST SG} {w : SG} {f : Sp E n ≃ₗ[E] Sp E n} (hf : d.IsLift w f)
    (v : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal) (z : Sp E n) :
    d.yOfAt v w z ↔ ∀ i : Fin n, IntAt w.1 ((qOf w.1 : E) * f.symm z i) ∧ redP w.1 ((qOf w.1 : E) * f.symm z i) = v w i := by sorry
