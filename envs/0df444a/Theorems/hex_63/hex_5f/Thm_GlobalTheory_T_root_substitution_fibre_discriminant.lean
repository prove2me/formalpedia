-- Prove2me | Theorems.hex_63.hex_5f.Thm_GlobalTheory_T_root_substitution_fibre_discriminant
-- name    : GlobalTheory.T.root_substitution_fibre_discriminant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:26:50.497045+00:00
-- url     : https://prove2.me/theorems/635f14bc-74bd-5562-afeb-8fb255d6cf51
-- title:
--   T: root substitution fibre discriminant
-- statement:
--   The T construction uses the root substitution fibre discriminant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionFibreDiscriminantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminant
import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionFibreDiscriminantStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.root_substitution_fibre_discriminant : ∀ (D : D7) (O : Setup D), GlobalTheory.GoodMetric.antisymm (aeval (GlobalTheory.RelabDR.rootSub O) (fibPt D.what₂.Tau O.N O.j)) = GlobalTheory.GoodMetric.rootDiscr O.S.Dw.mult := by sorry
