-- Prove2me | Theorems.hex_50.hex_f6.Thm_UpperTheory_V_Z_GSp4Splitting_Low_eq_zero_of_anti
-- name    : UpperTheory.V.Z.GSp4Splitting.Low.eq_zero_of_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:29:26.775475+00:00
-- url     : https://prove2.me/theorems/50f6bf19-ee1d-580b-bc3a-dca1545c79b0
-- title:
--   Low: eq zero of anti
-- statement:
--   The Low construction uses the eq zero of anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4GeometricSide/LowTypeB.lean#L65-L69

import Definitions.hex_bd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeA
import Definitions.hex_dd.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGK
import Definitions.hex_7c.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PTensorGl
import Definitions.hex_74.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PLieInv
import Definitions.hex_83.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_LowTypeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PositivityTheory.RgBcC.RealD PositivityTheory.Rg.Cz Formalism.REAL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.GSp4Splitting UpperTheory.V.Z.GSp4Splitting.Low
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem UpperTheory.V.Z.GSp4Splitting.Low.eq_zero_of_anti {P : Type} (σ : Equiv.Perm P) (f : TV n M P) (h : pm σ f = -f) (I : P → Fin n)
    (hI : I ∘ σ = I) : f I = 0 := by sorry
