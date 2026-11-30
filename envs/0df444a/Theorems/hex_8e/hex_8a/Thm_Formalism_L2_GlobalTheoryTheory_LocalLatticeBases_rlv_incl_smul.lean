-- Prove2me | Theorems.hex_8e.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_incl_smul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_incl_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:05:15.911512+00:00
-- url     : https://prove2.me/theorems/8e8a0929-abd7-5ece-b30c-fa27eb1f9ff1
-- title:
--   Local Lattice Bases: rlv incl smul
-- statement:
--   The Local Lattice Bases construction uses the rlv incl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRLocV.lean#L51-L58

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_c6.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrLoc
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_incl_smul (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) (y : E) :
    inclE (F := F) (v.adicCompletion F) ((algebraMap (𝓞 F) (𝓞 E) r) • y) =
      inclE (F := F) (v.adicCompletion F) y * ((1 : E) ⊗ₜ[F] (algebraMap F (v.adicCompletion F) (r : F))) := by sorry
