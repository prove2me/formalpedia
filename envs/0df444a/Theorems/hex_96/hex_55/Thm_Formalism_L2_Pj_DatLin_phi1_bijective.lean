-- Prove2me | Theorems.hex_96.hex_55.Thm_Formalism_L2_Pj_DatLin_phi1_bijective
-- name    : Formalism.L2.Pj.DatLin.phi1_bijective
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:42:34.022843+00:00
-- url     : https://prove2.me/theorems/96559129-fe2f-43b9-a0bd-3a952c040058
-- title:
--   Dat Lin: phi1 bijective
-- statement:
--   The Dat Lin construction uses the phi1 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatTheta.lean#L63-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatTheta.lean#L63-L85

import Mathlib
import Definitions.hex_99.hex_47.Def_Lemmata_FirstBlockLemmaH_Imports
import Definitions.hex_cd.hex_33.Def_Lemmata_GeneralBFactThirdVariant_Imports
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.DatLin
open NumberField TensorProduct
open scoped nonZeroDivisors ComplexConjugate
variable {E : Type} [Field E] [NumberField E]
variable (Ψ : Finset (E →+* ℂ))
variable {Ψ}

theorem Formalism.L2.Pj.DatLin.phi1_bijective (hΨ : ∀ σ : E →+* ℂ, σ ∈ Ψ ↔ ComplexEmbedding.conjugate σ ∉ Ψ) :
    Function.Bijective (phi1 Ψ) := by sorry
