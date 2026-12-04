-- Prove2me | Theorems.hex_72.hex_5b.Thm_Formalism_L2_Col_vb_exists_smul_mem_L
-- name    : Formalism.L2.Col.vb_exists_smul_mem_L
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:59.646861+00:00
-- url     : https://prove2.me/theorems/725b2832-4a72-533f-a0c4-bc0cf78dfb66
-- title:
--   Col: vb exists smul mem L
-- statement:
--   The Col construction uses the vb exists smul mem L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwL.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBwL.lean#L23-L41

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

theorem Formalism.L2.Col.vb_exists_smul_mem_L (hd : d.Ok) (ha : SepElt ST a) (P : ST) {y : Sp E n} (hy : y ∈ d.kerAt P) :
    ∃ s : 𝓞 E, s ∉ P.1.asIdeal ∧ s • y ∈ d.L := by sorry
