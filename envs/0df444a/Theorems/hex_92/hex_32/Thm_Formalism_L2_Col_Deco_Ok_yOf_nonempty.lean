-- Prove2me | Theorems.hex_92.hex_32.Thm_Formalism_L2_Col_Deco_Ok_yOf_nonempty
-- name    : Formalism.L2.Col.Deco.Ok.yOf_nonempty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:29:42.13807+00:00
-- url     : https://prove2.me/theorems/9232733f-cc10-541c-a67f-8f90b8c14873
-- title:
--   Ok: y Of nonempty
-- statement:
--   The Ok construction uses the y Of nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L89-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsYOfOfMemYbSet.lean#L89-L103

import Definitions.hex_6c.hex_81.Def_Formalism_LocalToGlobal_Columns_RefXi1Above
import Definitions.hex_56.hex_43.Def_Formalism_LocalToGlobal_Columns_ExistsYOfOfMemYbSet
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

theorem Formalism.L2.Col.Deco.Ok.yOf_nonempty {d : Deco E n ST SG} (hd : d.Ok) (G : ℕ) (hG0 : G ≠ 0) (Gw : SG → ℕ) (hG : ∀ w, Gw w * qOf w.1 = G)
    (hGw : ∀ w : SG, ((Gw w : ℕ) : 𝓞 E) ∉ w.1.asIdeal) (v : ∀ w : SG, Fin n → 𝓞 E ⧸ w.1.asIdeal) : ∃ y, y ∈ d.yOf v := by sorry
