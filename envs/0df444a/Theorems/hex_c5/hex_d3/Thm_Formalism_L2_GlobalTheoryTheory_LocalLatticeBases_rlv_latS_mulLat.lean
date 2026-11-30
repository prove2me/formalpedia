-- Prove2me | Theorems.hex_c5.hex_d3.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_latS_mulLat
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_latS_mulLat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:14.0576+00:00
-- url     : https://prove2.me/theorems/c5d379ad-507b-5a93-978a-60cdda1c2286
-- title:
--   Local Lattice Bases: rlv lat S mul Lat
-- statement:
--   The Local Lattice Bases construction uses the rlv lat S mul Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L82-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L82-L102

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_latS_mulLat {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (γ : Matrix (Fin n) (Fin n) E)
    (L : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E ⊗[F] v.adicCompletion F)
    (hx : x ∈ latS (F := F) (v.adicCompletion F) (intV E v) L) :
    (γ.map (inclE (F := F) (v.adicCompletion F))) *ᵥ x ∈ latS (F := F) (v.adicCompletion F) (intV E v) (mulLat γ L) := by sorry
