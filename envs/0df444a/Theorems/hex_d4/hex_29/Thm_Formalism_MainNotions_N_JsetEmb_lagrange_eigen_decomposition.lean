-- Prove2me | Theorems.hex_d4.hex_29.Thm_Formalism_MainNotions_N_JsetEmb_lagrange_eigen_decomposition
-- name    : Formalism.MainNotions.N.JsetEmb.lagrange_eigen_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:15:15.2658+00:00
-- url     : https://prove2.me/theorems/d429eeaa-8d5b-5c4a-8e73-627c586c8c69
-- title:
--   Jset Emb: lagrange eigen decomposition
-- statement:
--   The Jset Emb construction uses the lagrange eigen decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L65-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L65-L93

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]

theorem Formalism.MainNotions.N.JsetEmb.lagrange_eigen_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {v : ι → LL}
    (hv : Function.Injective v) (T : Module.End LL M)
    (hT : aeval T (Lagrange.nodal Finset.univ v) = 0) :
    (∀ i x, T (aeval T (Lagrange.basis Finset.univ v i) x) =
        v i • aeval T (Lagrange.basis Finset.univ v i) x) ∧
    (∀ x, ∑ i, aeval T (Lagrange.basis Finset.univ v i) x = x) ∧
    (∀ i j u, T u = v j • u →
        aeval T (Lagrange.basis Finset.univ v i) u = if i = j then u else 0) := by sorry
