-- Prove2me | Theorems.hex_c5.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_lp_smul_map
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.lp_smul_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:57.466991+00:00
-- url     : https://prove2.me/theorems/c5b66dbd-1f61-5713-be73-2bb2848feac2
-- title:
--   Unramified Trace: lp smul map
-- statement:
--   The Unramified Trace construction uses the lp smul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUPt0FOfVals.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/DUPt0FOfVals.lean#L15-L27

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.lp_smul_map (P : Ideal (𝓞 E)) [P.IsPrime] (A : Matrix (Fin n) (Fin n) E)
    (M N : Submodule (𝓞 E) (Fin n → E)) (h : ∀ m ∈ M, A *ᵥ m ∈ Formalism.HermitianLatticesTheory.localization₂ P N)
    (x : Fin n → E) (hx : x ∈ P • M) : A *ᵥ x ∈ Formalism.HermitianLatticesTheory.localization₂ P (P • N) := by sorry
