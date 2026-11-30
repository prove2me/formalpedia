-- Prove2me | Theorems.hex_9f.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mulLat_mul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_mulLat_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:05:16.124693+00:00
-- url     : https://prove2.me/theorems/9ffb25ee-0d5a-5792-9b70-0816c2130758
-- title:
--   Local Lattice Bases: rlv mul Lat mul
-- statement:
--   The Local Lattice Bases construction uses the rlv mul Lat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L225-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L225-L233

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_mulLat_mul {n : ℕ} (g g' : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) :
    mulLat (g * g') L = mulLat g (mulLat g' L) := by sorry
