-- Prove2me | Theorems.hex_c3.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_unramified_algebraic_weights
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.unramified_algebraic_weights
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:47.94883+00:00
-- url     : https://prove2.me/theorems/c3d825ac-9db8-545e-822b-67f8367451c2
-- title:
--   Local Lattice Bases: unramified algebraic weights
-- statement:
--   The Local Lattice Bases construction uses the unramified algebraic weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L20-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PKerAtP.lean#L20-L47

import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.unramified_algebraic_weights (A : AtTTied u) (v : (D.mem u).A.vT) :
    ∃ s : 𝓞 D.host.E, s ∉ A.Pv v ∧
      ∀ x ∈ A.Pv v, ∃ z : 𝓞 D.host.E, x * s = z * (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) := by sorry
