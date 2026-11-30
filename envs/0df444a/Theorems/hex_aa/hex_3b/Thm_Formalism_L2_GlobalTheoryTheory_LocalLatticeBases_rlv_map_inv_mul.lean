-- Prove2me | Theorems.hex_aa.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_map_inv_mul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_map_inv_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:14.096098+00:00
-- url     : https://prove2.me/theorems/aa3b871e-5dfb-575b-880c-7d9e5a463417
-- title:
--   Local Lattice Bases: rlv map inv mul
-- statement:
--   The Local Lattice Bases construction uses the rlv map inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L123-L126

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_map_inv_mul {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n] (φ : A →+* B) (g : GL n A)
    (w : n → B) : ((g⁻¹ : GL n A) : Matrix n n A).map φ *ᵥ ((g : Matrix n n A).map φ *ᵥ w) = w := by sorry
