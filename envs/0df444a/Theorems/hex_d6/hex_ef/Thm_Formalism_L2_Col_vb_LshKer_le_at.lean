-- Prove2me | Theorems.hex_d6.hex_ef.Thm_Formalism_L2_Col_vb_LshKer_le_at
-- name    : Formalism.L2.Col.vb_LshKer_le_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:59.84803+00:00
-- url     : https://prove2.me/theorems/d6efd43d-2969-5839-8b86-3ba6c5c3e8b7
-- title:
--   Col: vb Lsh Ker le at
-- statement:
--   The Col construction uses the vb Lsh Ker le at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwL.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwL.lean#L43-L51

import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
  {d : Deco E n ST SG} {a : 𝓞 E}

theorem Formalism.L2.Col.vb_LshKer_le_at (hd : d.Ok) (ha : SepElt ST a) (P : ST) {x : Sp E n} (hx : x ∈ d.LshKer P) :
    ∃ s : 𝓞 E, s ∉ P.1.asIdeal ∧ s • x ∈ d.L ⊔ P.1.asIdeal • d.Lsh := by sorry
