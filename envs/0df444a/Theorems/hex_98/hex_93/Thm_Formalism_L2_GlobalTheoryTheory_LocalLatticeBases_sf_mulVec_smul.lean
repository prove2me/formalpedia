-- Prove2me | Theorems.hex_98.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sf_mulVec_smul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sf_mulVec_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:09.158434+00:00
-- url     : https://prove2.me/theorems/98932dd0-eb2b-5d2f-bad2-9cde6aeb19f5
-- title:
--   Local Lattice Bases: sf mul Vec smul
-- statement:
--   The Local Lattice Bases construction uses the sf mul Vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L157-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L157-L164

import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
open Matrix Formalism.UG IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.sf_mulVec_smul {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
    (M : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) (s : intV E v)
    (w : Fin n → E ⊗[F] v.adicCompletion F) : M *ᵥ (s • w) = s • (M *ᵥ w) := by sorry
