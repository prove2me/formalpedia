-- Prove2me | Theorems.hex_50.hex_f0.Thm_Formalism_L2_Col_HPsymF_eq_comap_unipSym
-- name    : Formalism.L2.Col.HPsymF_eq_comap_unipSym
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:31:25.231652+00:00
-- url     : https://prove2.me/theorems/50f01ba2-000e-5da3-8d70-bad11202ef00
-- title:
--   Col: HPsym F eq comap unip Sym
-- statement:
--   The Col construction uses the HPsym F eq comap unip Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSym.lean#L162-L164

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {K : Type} [Field K]

theorem Formalism.L2.Col.HPsymF_eq_comap_unipSym (r k rS : ℕ) :
    HPsymF κ r k rS = (Formalism.L2.DIV.unipSym κ r rS k).comap (toSymOrd κ r k rS) := by sorry
