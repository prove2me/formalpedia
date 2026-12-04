-- Prove2me | Theorems.hex_b9.hex_6b.Thm_GlobalTheory_MuConj_conjP_involutive
-- name    : GlobalTheory.MuConj.conjP_involutive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:52:05.530501+00:00
-- url     : https://prove2.me/theorems/b96b39dc-cfe0-54b9-a341-993f7f499cfa
-- title:
--   Mu Conj: conj P involutive
-- statement:
--   The Mu Conj construction uses the conj P involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDivsOfMem.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDivsOfMem.lean#L15-L17

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Host
open GlobalTheory GlobalTheory.MuConj
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.MuConj.conjP_involutive (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry
