-- Prove2me | Theorems.hex_d3.hex_12.Thm_Formalism_L2_GenusGluing_Gen_asm_iota_std
-- name    : Formalism.L2.GenusGluing.Gen.asm_iota_std
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:14:45.278631+00:00
-- url     : https://prove2.me/theorems/d3120af4-468d-5320-8469-dc5301b3e4e2
-- title:
--   Gen: asm iota std
-- statement:
--   The Gen construction uses the asm iota std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/AsmOfMemComplF.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/AsmOfMemComplF.lean#L78-L81

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.asm_iota_std {n : ℕ} {y : Sp E n} (hy : y ∈ stdLat E n) (i : Fin n) : iA F E (y i) ∈ Formalism.L2.Herm.intAf F E := by sorry
